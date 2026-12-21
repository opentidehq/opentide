//! Sampling runs under the cost bound, and the estimator that extrapolates a
//! sample (`specs/backtest.md`, Execution plans, Cost bound).
//!
//! # The design
//!
//! The runs of a window (the population, `N` of them) are split into strata by
//! day of week and hour of day. The sample takes `n_h` of the `N_h` runs of
//! stratum `h`, at random but seeded by the rule's UUID and the window
//! ([`seed`]), so two backtests of one rule over one window pick the same runs.
//! At least two runs go to each stratum when the budget allows it. When it does
//! not, strata merge along the hour axis first (2, 3, 4, 6, 8, 12 then 24 hours
//! wide), and then across days of the week into one.
//!
//! Extrapolating the sample is the executor's: it reads each sampled run's
//! alerts and the day's population ([`super::Phase::population`]) and gives each
//! day's estimate with its 90% interval
//! (`opentide_compile::backtest::sample::extrapolate`).

use jiff::Timestamp;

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
    /// phase, run by run); ascending. The executor reads one count
    /// per entry, in this order.
    pub picked: Vec<usize>,
    /// The stratum (an index of [`Sample::strata`]) of each entry of `picked`.
    pub stratum_of: Vec<usize>,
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

    /// An hour falls in the bucket of its width that holds it: 07:00 at width 3 is 06:00.
    #[test]
    fn an_hour_falls_in_the_bucket_that_starts_at_its_multiple_of_the_width() {
        let (strata, of) = stratify(&[ts("2026-11-30T07:30:00Z")], 3, false);
        assert_eq!(of, [0]);
        assert_eq!(strata.len(), 1);
        assert_eq!(
            (strata[0].day, strata[0].hour, strata[0].width),
            (None, 6, 3)
        );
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

    /// `big` Mondays at 00:00 and `small` Mondays at 01:00, from 2026-11-30:
    /// two strata at every width of one hour.
    fn two_strata(big: usize, small: usize) -> Vec<Timestamp> {
        let monday = ts("2026-11-30T00:00:00Z");
        let weekly = |offset: u64, n: usize| -> Vec<Timestamp> {
            (0..n)
                .map(|i| {
                    monday
                        + Duration::from_hours(offset)
                        + Duration::from_hours(24 * 7 * u64::try_from(i).unwrap())
                })
                .collect()
        };
        let mut times = weekly(0, big);
        times.extend(weekly(1, small));
        times
    }

    fn sampled_of(sample: &Sample) -> Vec<(usize, usize)> {
        sample
            .strata
            .iter()
            .map(|s| (s.population, s.sampled))
            .collect()
    }

    #[test]
    fn every_stratum_gets_two_before_the_rest_follow_the_population() {
        // 4 of 20 and 4: two each, though the big one is five times the size
        let sample = draw(&two_strata(20, 4), 4, 1);
        assert_eq!(sampled_of(&sample), [(20, 2), (4, 2)]);
        // a stratum of one holds one, and the other takes the rest of the two
        let sample = draw(&two_strata(20, 1), 4, 1);
        assert_eq!(sampled_of(&sample), [(20, 3), (1, 1)]);
    }

    #[test]
    fn what_is_left_goes_to_the_largest_population_per_sampled_unit() {
        // 2 + 2, then six more: the 30 runs gain until 30 / (n + 1) falls to the
        // 10 runs' 10 / 3
        let sample = draw(&two_strata(30, 10), 10, 1);
        assert_eq!(sampled_of(&sample), [(30, 8), (10, 2)]);
        // equal populations: the tie goes to the earlier stratum
        let sample = draw(&two_strata(10, 10), 5, 1);
        assert_eq!(sampled_of(&sample), [(10, 3), (10, 2)]);
        // a stratum with fewer than its share keeps its two
        let sample = draw(&two_strata(30, 3), 20, 1);
        assert_eq!(sampled_of(&sample), [(30, 18), (3, 2)]);
        // a budget of the whole population takes every unit
        let sample = draw(&two_strata(30, 3), 33, 1);
        assert_eq!(sampled_of(&sample), [(30, 30), (3, 3)]);
    }

    #[test]
    fn each_stratum_draws_from_a_stream_of_its_own() {
        let times = two_strata(30, 10);
        let sample = draw(&times, 10, 42);
        // Units 0..30 are the first stratum's, 30..40 the second's: eight and two
        // of them, each stratum's draw seeded by its own index (a seed that
        // took the same stream for two strata would pick the same offsets).
        assert_eq!(sample.picked, [5, 10, 16, 18, 19, 21, 25, 28, 31, 32]);
        assert_eq!(sample.stratum_of, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1]);
        // the same seed picks the same units; another seed other ones
        assert_eq!(draw(&times, 10, 42), sample);
        assert_ne!(draw(&times, 10, 43).picked, sample.picked);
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

    #[test]
    fn each_pick_of_a_spread_lies_inside_its_own_part_of_the_population() {
        for seed in 0..64 {
            let picked = spread(100, 3, seed);
            assert_eq!(picked.len(), 3);
            assert!(picked[0] < 33, "{seed}: {picked:?}");
            assert!((33..66).contains(&picked[1]), "{seed}: {picked:?}");
            assert!((66..100).contains(&picked[2]), "{seed}: {picked:?}");
        }
        assert_eq!(spread(3, 3, 9), [0, 1, 2]);
    }
}
