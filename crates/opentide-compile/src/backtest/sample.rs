//! Extrapolating a sample of runs to a window (`specs/backtest.md`, Execution
//! plans, "Cost bound"): past `max_queries_per_rule` the planner replays a
//! stratified sample of the runs, and each day's count is the sampled runs'
//! alerts scaled to the runs the day holds, with a 90% interval.
//!
//! A pure function of its arguments, like the simulator.
//!
//! # The estimator
//!
//! A day is a stratum of `population` runs, of which some were sampled
//! (without replacement); `x` is the alerts of each sampled run.
//!
//! - The day's count is `population × mean(x)`.
//! - Its variance is `population² × (1 − n/population) × s² / n`, `n` the
//!   sampled runs and `s²` their sample variance; a day that was sampled in
//!   full (`n ≥ population`) has none.
//! - The variance of one run's alerts is at least its Poisson value, the
//!   mean (alerts of a run are counts): a sample that happens to be steady
//!   does not narrow the interval below it. One sampled run has no sample
//!   variance: its mean stands for it.
//! - A sample of nothing but zeros has no mean to scale: its upper bound is
//!   the rule of three, `3 / n` alerts a run over the `n` runs sampled, so a
//!   rule that alerts on one run in fifty is not `[0, 0]`. A day that was
//!   sampled in full is still exact.
//! - A day with runs and none sampled takes the mean alerts of a run over
//!   every sampled run, with a Poisson variance for its runs (the rule of
//!   three over every run sampled, when they were all zero).
//! - Days are independent: the variance of the mean over the window is the
//!   days' variances summed over the square of their number.
//!
//! The interval is `estimate ± 1.645 × sd`, its low end at least 0. The peak's
//! interval is the highest low and the highest high of the days.

use super::observation::Daily;
use super::result::{Range, SampleInterval};

/// The z-score of a two-sided 90% interval.
pub const Z90: f64 = 1.645;

/// One day's runs: how many there were, and the alerts of each that was
/// sampled.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stratum {
    /// The runs of the day before sampling.
    pub population: u32,
    /// The alerts each sampled run raised.
    pub sampled: Vec<u32>,
}

/// A sample, extrapolated.
#[derive(Debug, Clone, PartialEq)]
pub struct Extrapolated {
    /// Each day's estimate, rounded to whole alerts.
    pub daily: Daily,
    /// The 90% intervals of `daily_mean` and `daily_peak`.
    pub interval: SampleInterval,
}

/// One day's estimate and its variance.
fn day(stratum: &Stratum, pooled_mean: f64, sampled_runs: usize) -> (f64, f64) {
    let population = f64::from(stratum.population);
    let n = stratum.sampled.len();
    #[expect(clippy::cast_precision_loss, reason = "a run count is far below 2^52")]
    let count = n as f64;
    // Nothing but zeros, here (or nowhere, for a day with no sampled run):
    // the estimate is 0 and its upper bound the rule of three.
    let zeros_here = n > 0 && stratum.sampled.iter().all(|x| *x == 0);
    let zeros_pooled = n == 0 && pooled_mean == 0.0;
    if zeros_here || zeros_pooled {
        if n >= stratum.population as usize && n > 0 {
            return (0.0, 0.0);
        }
        #[expect(clippy::cast_precision_loss, reason = "a run count is far below 2^52")]
        let basis = if zeros_here {
            count
        } else {
            sampled_runs.max(1) as f64
        };
        let sd = population * 3.0 / basis / Z90;
        return (0.0, sd * sd);
    }
    if n == 0 {
        return (population * pooled_mean, population * pooled_mean);
    }
    let mean = stratum.sampled.iter().map(|x| f64::from(*x)).sum::<f64>() / count;
    let spread = if n == 1 {
        mean
    } else {
        let sample = stratum
            .sampled
            .iter()
            .map(|x| (f64::from(*x) - mean).powi(2))
            .sum::<f64>()
            / (count - 1.0);
        sample.max(mean)
    };
    let unsampled = (1.0 - count / population).max(0.0);
    let variance = if population == 0.0 {
        0.0
    } else {
        population * population * unsampled * spread / count
    };
    (population * mean, variance)
}

/// The days of `strata` extrapolated, in order.
pub fn extrapolate(strata: &[Stratum]) -> Extrapolated {
    let sampled_runs: usize = strata.iter().map(|s| s.sampled.len()).sum();
    let sampled_alerts: f64 = strata
        .iter()
        .flat_map(|s| s.sampled.iter())
        .map(|x| f64::from(*x))
        .sum();
    #[expect(clippy::cast_precision_loss, reason = "a run count is far below 2^52")]
    let pooled_mean = if sampled_runs == 0 {
        0.0
    } else {
        sampled_alerts / sampled_runs as f64
    };

    let days: Vec<(f64, f64)> = strata
        .iter()
        .map(|s| day(s, pooled_mean, sampled_runs))
        .collect();
    #[expect(clippy::cast_precision_loss, reason = "a day count is far below 2^52")]
    let count = days.len().max(1) as f64;
    let total: f64 = days.iter().map(|(estimate, _)| estimate).sum();
    let variance: f64 = days.iter().map(|(_, variance)| variance).sum();
    let mean = total / count;
    let sd_mean = variance.sqrt() / count;

    let mut peak = Range {
        low: 0.0,
        high: 0.0,
    };
    for (estimate, variance) in &days {
        let sd = variance.sqrt();
        peak.low = peak.low.max((estimate - Z90 * sd).max(0.0));
        peak.high = peak.high.max(estimate + Z90 * sd);
    }

    #[expect(
        clippy::cast_possible_truncation,
        clippy::cast_sign_loss,
        reason = "an estimate is at least 0, and a day's alerts fit u32"
    )]
    let daily = Daily::new(
        days.iter()
            .map(|(estimate, _)| estimate.round().clamp(0.0, f64::from(u32::MAX)) as u32)
            .collect(),
    );
    Extrapolated {
        daily,
        interval: SampleInterval {
            daily_mean: Range {
                low: (mean - Z90 * sd_mean).max(0.0),
                high: mean + Z90 * sd_mean,
            },
            daily_peak: peak,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn close(a: f64, b: f64) {
        assert!((a - b).abs() < 1e-9, "{a} is not {b}");
    }

    fn stratum(population: u32, sampled: &[u32]) -> Stratum {
        Stratum {
            population,
            sampled: sampled.to_vec(),
        }
    }

    #[test]
    fn a_day_sampled_in_full_is_exact_and_has_no_width() {
        let got = extrapolate(&[stratum(3, &[1, 2, 3])]);
        assert_eq!(got.daily, Daily::new(vec![6]));
        close(got.interval.daily_mean.low, 6.0);
        close(got.interval.daily_mean.high, 6.0);
        close(got.interval.daily_peak.low, 6.0);
        close(got.interval.daily_peak.high, 6.0);
    }

    #[test]
    fn more_sampled_than_the_population_has_no_width_either() {
        let got = extrapolate(&[stratum(2, &[1, 2, 3])]);
        // mean 2 × 2 runs.
        assert_eq!(got.daily, Daily::new(vec![4]));
        close(got.interval.daily_mean.high, 4.0);
    }

    #[test]
    fn one_sampled_run_stands_for_its_day_with_a_poisson_variance() {
        // 4 runs, one sampled with 3 alerts: 12; variance 16 × 0.75 × 3 = 36.
        let got = extrapolate(&[stratum(4, &[3])]);
        assert_eq!(got.daily, Daily::new(vec![12]));
        close(got.interval.daily_mean.high, 12.0 + Z90 * 6.0);
        close(got.interval.daily_mean.low, 12.0 - Z90 * 6.0);
    }

    #[test]
    fn two_sampled_runs_use_their_sample_variance() {
        // 10 runs, [2, 4]: mean 3, s² 2 is under its Poisson value 3, so the
        // spread is 3: variance 100 × 0.8 × 3 / 2 = 120.
        let got = extrapolate(&[stratum(10, &[2, 4])]);
        assert_eq!(got.daily, Daily::new(vec![30]));
        close(got.interval.daily_mean.high, 30.0 + Z90 * 120f64.sqrt());
        close(got.interval.daily_peak.high, 30.0 + Z90 * 120f64.sqrt());
    }

    #[test]
    fn a_spread_above_the_poisson_value_is_kept() {
        // 10 runs, [0, 10]: mean 5, s² 50: variance 100 × 0.8 × 50 / 2 = 2000.
        let got = extrapolate(&[stratum(10, &[0, 10])]);
        assert_eq!(got.daily, Daily::new(vec![50]));
        close(got.interval.daily_mean.high, 50.0 + Z90 * 2000f64.sqrt());
    }

    #[test]
    fn three_sampled_runs_divide_their_squares_by_two() {
        // 10 runs, [0, 0, 12]: mean 4, s² (16 + 16 + 64) / 2 = 48 is above its
        // Poisson value 4: variance 100 × 0.7 × 48 / 3 = 1120.
        let got = extrapolate(&[stratum(10, &[0, 0, 12])]);
        assert_eq!(got.daily, Daily::new(vec![40]));
        close(got.interval.daily_mean.high, 40.0 + Z90 * 1120f64.sqrt());
    }

    #[test]
    fn the_low_end_is_never_below_zero() {
        // 4 runs, [1]: 4, variance 16 × 0.75 × 1 = 12, 4 - 1.645 × 3.46 < 0.
        let got = extrapolate(&[stratum(4, &[1])]);
        close(got.interval.daily_mean.low, 0.0);
        close(got.interval.daily_peak.low, 0.0);
        close(got.interval.daily_mean.high, 4.0 + Z90 * 12f64.sqrt());
    }

    #[test]
    fn a_day_with_no_sampled_run_takes_the_pooled_mean() {
        // Pooled mean 4 over the one sampled run. Day 0: 2 × 4 = 8, variance
        // 2 × 4 = 8. Day 1: 2 runs, [4]: 8, variance 4 × 0.5 × 4 = 8.
        let got = extrapolate(&[stratum(2, &[]), stratum(2, &[4])]);
        assert_eq!(got.daily, Daily::new(vec![8, 8]));
        // The variances sum to 16: the mean's sd is 4 / 2 = 2.
        close(got.interval.daily_mean.high, 8.0 + Z90 * 2.0);
    }

    #[test]
    fn with_nothing_sampled_anywhere_the_estimate_is_zero_and_the_bound_is_the_rule_of_three() {
        // Two days of 5 runs, none sampled: 3 / 1 an assumed run, 15 a day;
        // the mean's variance is the two days' over 2²: 15 × sqrt(2) / 2.
        let got = extrapolate(&[stratum(5, &[]), stratum(5, &[])]);
        assert_eq!(got.daily, Daily::new(vec![0, 0]));
        close(got.interval.daily_mean.low, 0.0);
        close(got.interval.daily_mean.high, 15.0 * 2f64.sqrt() / 2.0);
        close(got.interval.daily_peak.low, 0.0);
        close(got.interval.daily_peak.high, 15.0);
    }

    #[test]
    fn a_sample_of_zeros_is_not_certain_of_zero() {
        // 10 runs, 4 sampled, all 0: the rule of three bounds a run at 3 / 4,
        // so the day at 7.5. A rule that alerts on one run in fifty can look
        // like this.
        let got = extrapolate(&[stratum(10, &[0, 0, 0, 0])]);
        assert_eq!(got.daily, Daily::new(vec![0]));
        close(got.interval.daily_mean.low, 0.0);
        close(got.interval.daily_mean.high, 7.5);
        close(got.interval.daily_peak.high, 7.5);
    }

    #[test]
    fn one_sampled_run_of_zero_is_bounded_by_three_a_run() {
        let got = extrapolate(&[stratum(4, &[0])]);
        close(got.interval.daily_mean.high, 12.0);
    }

    #[test]
    fn a_day_sampled_in_full_with_zeros_is_exactly_zero() {
        let got = extrapolate(&[stratum(4, &[0, 0, 0, 0])]);
        close(got.interval.daily_mean.high, 0.0);
    }

    #[test]
    fn a_day_with_no_sampled_run_beside_days_of_zeros_takes_the_rule_of_three_over_all_the_runs() {
        // 6 runs sampled in all, all 0: an unsampled day of 12 runs is bounded
        // at 12 × 3 / 6 = 6.
        let got = extrapolate(&[stratum(12, &[]), stratum(6, &[0, 0, 0, 0, 0, 0])]);
        assert_eq!(got.daily, Daily::new(vec![0, 0]));
        close(got.interval.daily_peak.high, 6.0);
    }

    #[test]
    fn a_day_with_no_runs_is_zero_whatever_was_sampled() {
        let got = extrapolate(&[stratum(0, &[7])]);
        assert_eq!(got.daily, Daily::new(vec![0]));
        close(got.interval.daily_mean.high, 0.0);
    }

    #[test]
    fn the_peak_is_the_highest_low_and_the_highest_high_of_the_days() {
        // Day 0: 3 runs fully sampled [5,5,5]: 15, no width. Day 1: 4 runs,
        // [2]: 8, variance 16 × 0.75 × 2 = 24.
        let got = extrapolate(&[stratum(3, &[5, 5, 5]), stratum(4, &[2])]);
        assert_eq!(got.daily, Daily::new(vec![15, 8]));
        close(got.interval.daily_peak.low, 15.0);
        close(
            got.interval.daily_peak.high,
            (8.0 + Z90 * 24f64.sqrt()).max(15.0),
        );
        // The mean over two days: (15 + 8) / 2, sd sqrt(24) / 2.
        close(
            got.interval.daily_mean.high,
            11.5 + Z90 * 24f64.sqrt() / 2.0,
        );
    }

    #[test]
    fn no_days_is_nothing() {
        let got = extrapolate(&[]);
        assert_eq!(got.daily, Daily::new(vec![]));
        close(got.interval.daily_mean.high, 0.0);
    }
}
