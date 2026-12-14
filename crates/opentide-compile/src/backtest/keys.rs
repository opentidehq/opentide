//! The noisiest grouping keys of a result (`--samples N`, `specs/backtest.md`,
//! "Data stays out of reports"): a count per key, the top N kept, in memory
//! that does not grow with the tenant.
//!
//! A pure function of the alerts it is given, like the simulator. The tally is
//! the Space-Saving algorithm: at most `capacity` keys are tracked, and a new
//! key past it takes the place of the one with the fewest alerts, inheriting
//! its count plus one. While no more than `capacity` distinct keys have been
//! seen the counts are exact; past it a key's count is an upper bound (it can
//! be too high by at most what the keys that left had raised), and the keys
//! that raised more than that over the window are all kept. Everything is
//! deterministic: of two keys with the same count the one that sorts first is
//! the noisier one and is the one that stays.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet};

use super::result::Sample;

/// How many distinct keys a tally follows before it evicts: 10,000, which is
/// far more than a report shows and a few megabytes at most.
pub const MAX_TRACKED_KEYS: usize = 10_000;

/// A bounded tally of alerts per grouping key.
#[derive(Debug, Clone)]
pub struct TopKeys {
    capacity: usize,
    counts: BTreeMap<Vec<String>, u64>,
    /// The keys by `(count, key)`, the first being the one to evict: the
    /// fewest alerts, and of those the key that sorts last.
    order: BTreeSet<(u64, Reverse<Vec<String>>)>,
    evicted: bool,
}

impl Default for TopKeys {
    fn default() -> Self {
        Self::new(MAX_TRACKED_KEYS)
    }
}

impl TopKeys {
    /// A tally that follows at most `capacity` keys (at least one).
    pub fn new(capacity: usize) -> Self {
        Self {
            capacity: capacity.max(1),
            counts: BTreeMap::new(),
            order: BTreeSet::new(),
            evicted: false,
        }
    }

    /// Counts one alert of `key`. An alert with no key (an alert of the
    /// whole rule, or of a rule whose alerts are not grouped) is no entity's:
    /// it is not counted.
    pub fn add(&mut self, key: &[String]) {
        if key.is_empty() {
            return;
        }
        if let Some(count) = self.counts.get_mut(key) {
            self.order.remove(&(*count, Reverse(key.to_vec())));
            *count += 1;
            self.order.insert((*count, Reverse(key.to_vec())));
            return;
        }
        let mut count = 1;
        if self.counts.len() >= self.capacity
            && let Some(least) = self.order.pop_first()
        {
            self.counts.remove(&least.1.0);
            // The key that took its place inherits what it had raised.
            count = least.0 + 1;
            self.evicted = true;
        }
        self.counts.insert(key.to_vec(), count);
        self.order.insert((count, Reverse(key.to_vec())));
    }

    /// Whether a key was ever evicted: the counts are then upper bounds.
    pub fn exact(&self) -> bool {
        !self.evicted
    }

    /// How many distinct keys are followed.
    pub fn len(&self) -> usize {
        self.counts.len()
    }

    /// Whether no key is followed.
    pub fn is_empty(&self) -> bool {
        self.counts.is_empty()
    }

    /// The `n` noisiest keys: the most alerts first, and of equal counts the
    /// key that sorts first.
    pub fn top(&self, n: usize) -> Vec<Sample> {
        let mut all: Vec<Sample> = self
            .counts
            .iter()
            .map(|(key, alerts)| Sample {
                key: key.clone(),
                alerts: *alerts,
            })
            .collect();
        all.sort_by(|a, b| b.alerts.cmp(&a.alerts).then_with(|| a.key.cmp(&b.key)));
        all.truncate(n);
        all
    }
}

/// The `n` noisiest keys of `alerts`.
pub fn top<'a>(keys: impl IntoIterator<Item = &'a [String]>, n: usize) -> Vec<Sample> {
    let mut tally = TopKeys::default();
    for key in keys {
        tally.add(key);
    }
    tally.top(n)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn key(parts: &[&str]) -> Vec<String> {
        parts.iter().map(|part| (*part).to_owned()).collect()
    }

    fn sample(parts: &[&str], alerts: u64) -> Sample {
        Sample {
            key: key(parts),
            alerts,
        }
    }

    fn tally(capacity: usize, alerts: &[&[&str]]) -> TopKeys {
        let mut tally = TopKeys::new(capacity);
        for alert in alerts {
            tally.add(&key(alert));
        }
        tally
    }

    #[test]
    fn the_noisiest_keys_come_first_with_exact_counts() {
        let tally = tally(
            100,
            &[
                &["bob"],
                &["alice"],
                &["bob"],
                &["carol"],
                &["bob"],
                &["alice"],
            ],
        );
        assert_eq!(
            tally.top(10),
            vec![
                sample(&["bob"], 3),
                sample(&["alice"], 2),
                sample(&["carol"], 1)
            ]
        );
        assert!(tally.exact());
        assert_eq!(tally.len(), 3);
    }

    #[test]
    fn at_most_n_are_returned_and_n_of_zero_is_none() {
        let tally = tally(100, &[&["a"], &["a"], &["b"], &["c"]]);
        assert_eq!(tally.top(1), vec![sample(&["a"], 2)]);
        assert_eq!(tally.top(2).len(), 2);
        assert_eq!(tally.top(0), Vec::new());
        assert_eq!(tally.top(99).len(), 3);
    }

    #[test]
    fn equal_counts_are_ordered_by_key_not_by_arrival() {
        let forwards = tally(100, &[&["b"], &["a"], &["c"]]);
        let backwards = tally(100, &[&["c"], &["a"], &["b"]]);
        let expected = vec![sample(&["a"], 1), sample(&["b"], 1), sample(&["c"], 1)];
        assert_eq!(forwards.top(3), expected);
        assert_eq!(backwards.top(3), expected);
        // The cut falls on the same key whatever the order.
        assert_eq!(forwards.top(2), backwards.top(2));
        // A key is compared by its values in order, multi-byte text included.
        let wide = tally(100, &[&["é", "x"], &["e", "z"], &["e", "y"]]);
        assert_eq!(
            wide.top(3),
            vec![
                sample(&["e", "y"], 1),
                sample(&["e", "z"], 1),
                sample(&["é", "x"], 1)
            ]
        );
    }

    #[test]
    fn an_alert_with_no_key_is_nobodys() {
        let tally = tally(100, &[&[], &["a"], &[]]);
        assert_eq!(tally.top(5), vec![sample(&["a"], 1)]);
        assert!(!tally.is_empty());
        assert!(super::tests::tally(100, &[&[]]).is_empty());
    }

    #[test]
    fn a_key_is_its_whole_tuple_of_values() {
        let tally = tally(100, &[&["a", "x"], &["a", "y"], &["a", "x"]]);
        assert_eq!(
            tally.top(5),
            vec![sample(&["a", "x"], 2), sample(&["a", "y"], 1)]
        );
    }

    #[test]
    fn memory_is_bounded_and_the_heavy_keys_survive_the_eviction() {
        // Capacity 4: `big` and `mid` each raise over a quarter of the 200
        // alerts, so the tally must keep them (Space-Saving keeps every key
        // over N / capacity); 40 keys that raise one alert each pass by.
        let mut tally = TopKeys::new(4);
        for _ in 0..100 {
            tally.add(&key(&["big"]));
        }
        for _ in 0..60 {
            tally.add(&key(&["mid"]));
        }
        for n in 0..40 {
            tally.add(&key(&[&format!("once-{n:02}")]));
        }
        assert_eq!(tally.len(), 4);
        assert!(!tally.exact());
        let top = tally.top(2);
        assert_eq!(top[0].key, key(&["big"]));
        assert_eq!(top[1].key, key(&["mid"]));
        // A count past the capacity is an upper bound: never below the truth.
        assert!(top[0].alerts >= 100);
        assert!(top[1].alerts >= 60);
    }

    #[test]
    fn until_the_capacity_is_reached_nothing_is_evicted() {
        let mut tally = TopKeys::new(3);
        for name in ["a", "b", "c"] {
            tally.add(&key(&[name]));
        }
        assert!(tally.exact());
        // The fourth key evicts one, and says the counts are no longer exact.
        tally.add(&key(&["d"]));
        assert!(!tally.exact());
        assert_eq!(tally.len(), 3);
    }

    #[test]
    fn the_key_evicted_is_the_quietest_and_of_equals_the_one_that_sorts_last() {
        let mut tally = TopKeys::new(2);
        tally.add(&key(&["a"]));
        tally.add(&key(&["a"]));
        tally.add(&key(&["b"]));
        tally.add(&key(&["c"]));
        // `b` (one alert) went, and `c` took its place with 1 + 1.
        assert_eq!(tally.top(5), vec![sample(&["a"], 2), sample(&["c"], 2)]);
        // With equal counts `z` goes before `m`; `q` inherits `z`'s one alert
        // and so is the noisier of the two that stay.
        let mut tally = TopKeys::new(2);
        tally.add(&key(&["m"]));
        tally.add(&key(&["z"]));
        tally.add(&key(&["q"]));
        let kept: Vec<Vec<String>> = tally.top(5).into_iter().map(|s| s.key).collect();
        assert_eq!(kept, vec![key(&["q"]), key(&["m"])]);
    }

    #[test]
    fn a_capacity_of_zero_follows_one_key() {
        let tally = tally(0, &[&["a"], &["b"]]);
        assert_eq!(tally.len(), 1);
    }

    #[test]
    fn the_free_function_is_the_top_of_a_default_tally() {
        let keys = [key(&["x"]), key(&["y"]), key(&["x"])];
        let got = top(keys.iter().map(Vec::as_slice), 1);
        assert_eq!(got, vec![sample(&["x"], 2)]);
    }
}
