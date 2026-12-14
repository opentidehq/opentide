//! Sampling runs under the cost bound, and the estimator that extrapolates a
//! sample (`specs/backtest.md`, Execution plans, Cost bound).
//!
//! # The estimator
//!
//! The runs of a window (the population, `N` of them) are split into strata by
//! day of week and hour of day. The sample takes `n_h` of the `N_h` runs of
//! stratum `h`, at random but seeded by the rule's UUID and the window
//! ([`seed`]), so two backtests of one rule over one window pick the same runs.
//!
//! The total over the window is estimated as `sum_h N_h * mean_h`, with
//! variance `sum_h N_h^2 * (1 - n_h / N_h) * s_h^2 / n_h` (the finite-population
//! correction; `s_h^2` is the sample variance of stratum `h`, 0 for a stratum
//! with one sampled run). The 90% interval is the estimate `+- 1.645` standard
//! deviations, its lower end never below what the sample itself counted.
//!
//! **Assumptions.** The estimator is the normal approximation for a sum, so it
//! is not exact for a heavy-tailed rule (a few runs with a burst of alerts that
//! the sample misses make the interval too narrow); the gate checks the upper
//! bound, which is conservative only where runs within a stratum resemble each
//! other. When the sample is too small for every (day, hour) stratum to hold two
//! runs, strata merge along the hour axis first (2, 3, 4, 6, 8, 12 then 24
//! hours wide), and then across days of the week into one. A sample of one run
//! in a stratum cannot estimate its variance, so the interval of a single-run
//! sample is the point estimate.

use jiff::Timestamp;

/// The z-score of a two-sided 90% interval.
const Z90: f64 = 1.645;

/// The hour widths strata merge through, finest first.
const WIDTHS: [u8; 8] = [1, 2, 3, 4, 6, 8, 12, 24];

/// A group of the population that the sample draws from separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stratum {
    /// The day of the week, 0 for Monday; `None` when days are merged.
    pub day: Option<u8>,
    /// The first hour of day it holds.
    pub hour: u8,
    /// How many hours it spans: 1 to 24.
    pub width: u8,
    /// How many units of the population fall in it (`N_h`).
    pub population: usize,
    /// How many of them the sample took (`n_h`).
    pub sampled: usize,
}

/// The 90% interval of an extrapolated count.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Interval {
    /// The point estimate.
    pub estimate: f64,
    /// The lower end, never below what the sample counted.
    pub low: f64,
    /// The upper end, which the budget is checked on.
    pub high: f64,
}

/// The runs (or chunks) a cost-bounded plan replays, out of `population` of
/// them. Not [`opentide_compile::backtest::Sample`], which is a grouping key of
/// `--samples`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sample {
    /// How many units the window holds before sampling.
    pub population: usize,
    /// The strata, in order of day then hour.
    pub strata: Vec<Stratum>,
    /// The units taken, as indexes into the population in order (phase by
    /// phase, run by run); ascending. [`Sample::extrapolate`] takes one count
    /// per entry, in this order.
    pub picked: Vec<usize>,
    /// The stratum (an index of [`Sample::strata`]) of each entry of `picked`.
    pub stratum_of: Vec<usize>,
}

impl Sample {
    /// The estimate and 90% interval of the total over the whole population,
    /// given `counts[i]` for the unit `picked[i]`: the stratified estimator of
    /// the module docs. `None` when `counts` is not one per picked unit.
    pub fn extrapolate(&self, counts: &[u64]) -> Option<Interval> {
        if counts.len() != self.picked.len() {
            return None;
        }
        let mut estimate = 0.0;
        let mut variance = 0.0;
        for (index, stratum) in self.strata.iter().enumerate() {
            let values: Vec<f64> = counts
                .iter()
                .zip(&self.stratum_of)
                .filter(|(_, of)| **of == index)
                .map(|(count, _)| count_as_f64(*count))
                .collect();
            if values.is_empty() {
                continue;
            }
            let n = len_as_f64(values.len());
            let population = len_as_f64(stratum.population);
            let mean = values.iter().sum::<f64>() / n;
            estimate += population * mean;
            if values.len() > 1 {
                let spread = values.iter().map(|v| (v - mean).powi(2)).sum::<f64>() / (n - 1.0);
                variance += population.powi(2) * (1.0 - n / population) * spread / n;
            }
        }
        let sampled: f64 = counts.iter().map(|count| count_as_f64(*count)).sum();
        let half = Z90 * variance.max(0.0).sqrt();
        Some(Interval {
            estimate,
            low: (estimate - half).max(sampled),
            high: estimate + half,
        })
    }
}

#[expect(clippy::cast_precision_loss, reason = "counts are far below 2^52")]
fn count_as_f64(count: u64) -> f64 {
    count as f64
}

#[expect(clippy::cast_precision_loss, reason = "lengths are far below 2^52")]
fn len_as_f64(len: usize) -> f64 {
    len as f64
}

/// A seed from the rule's UUID and the window, so that two backtests of one rule
/// over one window sample the same runs (FNV-1a over the UUID's bytes and the
/// window's bounds, then one SplitMix64 round).
pub fn seed(rule_uuid: &str, from: Timestamp, to: Timestamp) -> u64 {
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let bytes = rule_uuid
        .bytes()
        .chain(from.as_second().to_le_bytes())
        .chain(to.as_second().to_le_bytes());
    for byte in bytes {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    splitmix(hash)
}

/// One SplitMix64 step: the output for `state`.
fn splitmix(state: u64) -> u64 {
    let mut z = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// A deterministic stream of numbers from a seed.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        splitmix(self.0)
    }

    /// A number in `0..bound` (`bound` above 0).
    fn below(&mut self, bound: usize) -> usize {
        let bound = u64::try_from(bound).unwrap_or(u64::MAX).max(1);
        usize::try_from(self.next() % bound).unwrap_or(0)
    }
}

/// The (day of week from Monday, hour of day) of `t` in UTC. The epoch fell on
/// a Thursday.
fn day_and_hour(t: Timestamp) -> (u8, u8) {
    let seconds = t.as_second();
    let day = (seconds.div_euclid(86_400) + 3).rem_euclid(7);
    let hour = seconds.rem_euclid(86_400) / 3_600;
    (
        u8::try_from(day).unwrap_or(0),
        u8::try_from(hour).unwrap_or(0),
    )
}

/// Which stratum each unit of `times` falls in at an hour `width`, and the
/// strata, with day merged when `by_day` is false.
fn stratify(times: &[Timestamp], width: u8, by_day: bool) -> (Vec<Stratum>, Vec<usize>) {
    let mut keys: Vec<(u8, u8)> = times
        .iter()
        .map(|t| {
            let (day, hour) = day_and_hour(*t);
            (if by_day { day } else { 0 }, hour / width * width)
        })
        .collect();
    let mut strata: Vec<Stratum> = Vec::new();
    let mut sorted = keys.clone();
    sorted.sort_unstable();
    sorted.dedup();
    for (day, hour) in &sorted {
        strata.push(Stratum {
            day: by_day.then_some(*day),
            hour: *hour,
            width,
            population: 0,
            sampled: 0,
        });
    }
    let of: Vec<usize> = keys
        .drain(..)
        .map(|key| sorted.binary_search(&key).unwrap_or(0))
        .collect();
    for index in &of {
        strata[*index].population += 1;
    }
    (strata, of)
}

/// Takes `budget` of the units at `times` (their instants, in the order of the
/// population), stratified by day of week and hour of day, deterministic in
/// `seed`. A `budget` of the whole population (or more) takes every unit.
pub fn draw(times: &[Timestamp], budget: usize, seed: u64) -> Sample {
    let population = times.len();
    let mut chosen = None;
    for width in WIDTHS {
        let (strata, of) = stratify(times, width, true);
        if budget >= population || budget >= 2 * strata.len() {
            chosen = Some((strata, of));
            break;
        }
    }
    let (mut strata, of) = chosen.unwrap_or_else(|| stratify(times, 24, false));

    // Allocation: two to each stratum (or all it has, or what the budget
    // allows), then one at a time to the
    // stratum with the largest population per sampled unit (Jefferson's rule).
    let budget = budget.min(population);
    let mut left = budget;
    for _ in 0..2 {
        for stratum in &mut strata {
            if left > 0 && stratum.sampled < stratum.population {
                stratum.sampled += 1;
                left -= 1;
            }
        }
    }
    while left > 0 {
        let next = strata
            .iter()
            .enumerate()
            .filter(|(_, s)| s.sampled < s.population)
            .max_by(|(ia, a), (ib, b)| {
                (a.population * (b.sampled + 1))
                    .cmp(&(b.population * (a.sampled + 1)))
                    .then(ib.cmp(ia))
            })
            .map(|(index, _)| index);
        let Some(index) = next else { break };
        strata[index].sampled += 1;
        left -= 1;
    }

    // Draw each stratum's units without replacement.
    let mut picked: Vec<(usize, usize)> = Vec::new();
    for (index, stratum) in strata.iter().enumerate() {
        let mut members: Vec<usize> = of
            .iter()
            .enumerate()
            .filter(|(_, stratum_of)| **stratum_of == index)
            .map(|(unit, _)| unit)
            .collect();
        let mut rng = Rng(seed ^ splitmix(index as u64 + 1));
        for slot in 0..stratum.sampled.min(members.len()) {
            let swap = slot + rng.below(members.len() - slot);
            members.swap(slot, swap);
            picked.push((members[slot], index));
        }
    }
    picked.sort_unstable();
    Sample {
        population,
        strata,
        picked: picked.iter().map(|(unit, _)| *unit).collect(),
        stratum_of: picked.iter().map(|(_, stratum)| *stratum).collect(),
    }
}

/// `n` units of `0..population`, spread by thirds, deterministic in `seed`: one
/// in each of three equal parts for `n` of 3. For the self-check's runs.
pub fn spread(population: usize, n: usize, seed: u64) -> Vec<usize> {
    if population <= n {
        return (0..population).collect();
    }
    let mut rng = Rng(seed);
    (0..n)
        .map(|part| {
            let from = population * part / n;
            let to = population * (part + 1) / n;
            from + rng.below(to - from)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::time::Duration;

    use super::*;

    fn ts(text: &str) -> Timestamp {
        text.parse().unwrap()
    }

    /// `n` hourly instants from 2026-11-30 00:00 (a Monday).
    fn hourly(n: usize) -> Vec<Timestamp> {
        let start = ts("2026-11-30T00:00:00Z");
        (0..n)
            .map(|i| start + Duration::from_hours(u64::try_from(i).unwrap()))
            .collect()
    }

    #[test]
    fn the_estimator_matches_a_worked_example() {
        // Two strata of 10 runs each, 2 sampled in each.
        let sample = Sample {
            population: 20,
            strata: vec![
                Stratum {
                    day: Some(0),
                    hour: 0,
                    width: 1,
                    population: 10,
                    sampled: 2,
                },
                Stratum {
                    day: Some(0),
                    hour: 1,
                    width: 1,
                    population: 10,
                    sampled: 2,
                },
            ],
            picked: vec![0, 1, 2, 3],
            stratum_of: vec![0, 0, 1, 1],
        };
        // Stratum 0: counts 2, 4: mean 3, s^2 = 2; stratum 1: 10, 12: mean 11, s^2 = 2.
        // estimate = 10*3 + 10*11 = 140
        // variance = 2 * (100 * (1 - 2/10) * 2 / 2) = 160; sd = 12.6491...
        // half = 1.645 * 12.6491 = 20.8082...
        let interval = sample.extrapolate(&[2, 4, 10, 12]).unwrap();
        assert!((interval.estimate - 140.0).abs() < 1e-9, "{interval:?}");
        assert!((interval.low - 119.191_8).abs() < 1e-3, "{interval:?}");
        assert!((interval.high - 160.808_2).abs() < 1e-3, "{interval:?}");
    }

    #[test]
    fn the_lower_end_is_floored_at_what_the_sample_counted() {
        let sample = Sample {
            population: 10,
            strata: vec![Stratum {
                day: None,
                hour: 0,
                width: 24,
                population: 10,
                sampled: 2,
            }],
            picked: vec![0, 1],
            stratum_of: vec![0, 0],
        };
        // Counts 0 and 1000: the estimate is 5000, the half-width is far above
        // it, and the sample itself counted 1000.
        let interval = sample.extrapolate(&[0, 1000]).unwrap();
        assert!((interval.estimate - 5000.0).abs() < 1e-9);
        assert!((interval.low - 1000.0).abs() < 1e-9, "{interval:?}");
        assert!(interval.high > 5000.0);
    }

    #[test]
    fn a_census_has_no_variance() {
        let sample = Sample {
            population: 2,
            strata: vec![Stratum {
                day: None,
                hour: 0,
                width: 24,
                population: 2,
                sampled: 2,
            }],
            picked: vec![0, 1],
            stratum_of: vec![0, 0],
        };
        let interval = sample.extrapolate(&[3, 9]).unwrap();
        assert_eq!(
            (interval.estimate, interval.low, interval.high),
            (12.0, 12.0, 12.0)
        );
    }

    #[test]
    fn a_stratum_of_one_sampled_run_adds_no_variance() {
        let sample = Sample {
            population: 5,
            strata: vec![Stratum {
                day: None,
                hour: 0,
                width: 24,
                population: 5,
                sampled: 1,
            }],
            picked: vec![3],
            stratum_of: vec![0],
        };
        let interval = sample.extrapolate(&[7]).unwrap();
        assert_eq!(
            (interval.estimate, interval.low, interval.high),
            (35.0, 35.0, 35.0)
        );
    }

    #[test]
    fn counts_that_are_not_one_per_picked_unit_are_refused() {
        let sample = draw(&hourly(48), 10, 1);
        assert_eq!(sample.picked.len(), 10);
        assert!(sample.extrapolate(&[1; 9]).is_none());
        assert!(sample.extrapolate(&[1; 11]).is_none());
        assert!(sample.extrapolate(&[1; 10]).is_some());
    }

    #[test]
    fn a_constant_rule_is_estimated_exactly_with_no_width() {
        let sample = draw(&hourly(24 * 14), 60, 9);
        let counts = vec![3_u64; sample.picked.len()];
        let interval = sample.extrapolate(&counts).unwrap();
        assert!(
            (interval.estimate - 3.0 * 336.0).abs() < 1e-6,
            "{interval:?}"
        );
        assert!((interval.high - interval.estimate).abs() < 1e-6);
    }

    #[test]
    fn the_sample_has_the_budgeted_size_and_is_stratified() {
        let times = hourly(24 * 14);
        let sample = draw(&times, 168, 7);
        assert_eq!(sample.picked.len(), 168);
        assert_eq!(sample.population, 336);
        // Two sampled runs per stratum needs width 2: 7 days x 12 buckets = 84
        // strata of 4 runs each, 2 sampled in each.
        assert_eq!(sample.strata.len(), 84);
        assert!(sample.strata.iter().all(|s| s.width == 2));
        assert!(
            sample
                .strata
                .iter()
                .all(|s| s.population == 4 && s.sampled == 2)
        );
        assert!(sample.picked.windows(2).all(|pair| pair[0] < pair[1]));
    }

    #[test]
    fn a_small_budget_merges_hours_before_days() {
        let times = hourly(24 * 14);
        // 7 days x 24 hours = 168 strata at width 1; with 28 sampled runs the
        // finest granularity with two runs per stratum is width 6 (28 strata).
        let sample = draw(&times, 56, 3);
        assert_eq!(sample.strata.len(), 28);
        assert!(
            sample
                .strata
                .iter()
                .all(|s| s.width == 6 && s.day.is_some())
        );
        assert_eq!(sample.picked.len(), 56);
        assert!(sample.strata.iter().all(|s| s.sampled == 2));
    }

    #[test]
    fn a_tiny_budget_merges_days_too() {
        let times = hourly(24 * 14);
        let sample = draw(&times, 3, 3);
        assert_eq!(sample.strata.len(), 1);
        assert_eq!(sample.strata[0].day, None);
        assert_eq!(sample.picked.len(), 3);
    }

    #[test]
    fn a_budget_of_one_or_two_takes_exactly_that_many() {
        let times = hourly(24 * 14);
        for budget in [1, 2, 3] {
            let sample = draw(&times, budget, 3);
            assert_eq!(sample.picked.len(), budget, "budget {budget}");
            assert_eq!(
                sample.strata.iter().map(|s| s.sampled).sum::<usize>(),
                budget
            );
        }
    }

    #[test]
    fn a_budget_of_the_whole_population_takes_every_unit() {
        let times = hourly(10);
        let sample = draw(&times, 10, 3);
        assert_eq!(sample.picked, (0..10).collect::<Vec<_>>());
        let more = draw(&times, 99, 3);
        assert_eq!(more.picked, (0..10).collect::<Vec<_>>());
    }

    #[test]
    fn the_same_inputs_pick_the_same_runs_and_another_seed_picks_others() {
        let times = hourly(24 * 14);
        let a = draw(&times, 100, 11);
        assert_eq!(a, draw(&times, 100, 11));
        assert_ne!(a.picked, draw(&times, 100, 12).picked);
    }

    #[test]
    fn the_seed_depends_on_the_rule_and_the_window() {
        let (from, to) = (ts("2026-11-19T00:00:00Z"), ts("2026-12-03T00:00:00Z"));
        let base = seed("0000-aaaa", from, to);
        assert_eq!(base, seed("0000-aaaa", from, to));
        assert_ne!(base, seed("0000-aaab", from, to));
        assert_ne!(base, seed("0000-aaaa", from + Duration::from_hours(24), to));
        assert_ne!(base, seed("0000-aaaa", from, to + Duration::from_hours(24)));
    }

    #[test]
    fn the_spread_takes_one_unit_from_each_third() {
        let picks = spread(30, 3, 5);
        assert_eq!(picks.len(), 3);
        assert!(picks[0] < 10);
        assert!((10..20).contains(&picks[1]));
        assert!((20..30).contains(&picks[2]));
        assert_eq!(picks, spread(30, 3, 5));
    }

    #[test]
    fn a_population_of_n_or_fewer_is_taken_whole_by_the_spread() {
        assert_eq!(spread(3, 3, 5), [0, 1, 2]);
        assert_eq!(spread(2, 3, 5), [0, 1]);
        assert!(spread(0, 3, 5).is_empty());
        assert_eq!(spread(4, 3, 5).len(), 3);
    }

    #[test]
    fn days_and_hours_are_read_in_utc_from_monday() {
        // 2026-11-30 is a Monday; 2026-12-06 a Sunday.
        assert_eq!(day_and_hour(ts("2026-11-30T00:00:00Z")), (0, 0));
        assert_eq!(day_and_hour(ts("2026-12-06T23:59:59Z")), (6, 23));
    }
}
