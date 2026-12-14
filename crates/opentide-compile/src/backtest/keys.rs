//! The noisiest grouping keys of a result (`--samples N`, `specs/backtest.md`,
//! "Data stays out of reports"): a count per key, the top N kept.
//!
//! A pure function of the alerts it is given, like the simulator. The alerts
//! are already in memory when the executor has simulated them, so the counts
//! are exact: one entry per distinct key, never more than the alerts.

use std::collections::BTreeMap;

use super::result::Sample;

/// The `n` noisiest keys of `keys` (one per alert): the most alerts first, and
/// of equal counts the key that sorts first, so the cut falls on the same key
/// whatever the order the alerts came in. An alert with no key (an alert of the
/// whole rule, or of a rule whose alerts are not grouped) is no entity's and is
/// not counted.
pub fn top<'a>(keys: impl IntoIterator<Item = &'a [String]>, n: usize) -> Vec<Sample> {
    let mut counts: BTreeMap<&[String], u64> = BTreeMap::new();
    for key in keys.into_iter().filter(|key| !key.is_empty()) {
        *counts.entry(key).or_default() += 1;
    }
    let mut all: Vec<Sample> = counts
        .into_iter()
        .map(|(key, alerts)| Sample {
            key: key.to_vec(),
            alerts,
        })
        .collect();
    // `counts` iterates in key order and the sort is stable: equal counts stay
    // in key order.
    all.sort_by_key(|sample| std::cmp::Reverse(sample.alerts));
    all.truncate(n);
    all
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

    fn tally(alerts: &[&[&str]], n: usize) -> Vec<Sample> {
        let keys: Vec<Vec<String>> = alerts.iter().map(|alert| key(alert)).collect();
        top(keys.iter().map(Vec::as_slice), n)
    }

    #[test]
    fn the_noisiest_keys_come_first_with_exact_counts() {
        assert_eq!(
            tally(
                &[
                    &["bob"],
                    &["alice"],
                    &["bob"],
                    &["carol"],
                    &["bob"],
                    &["alice"]
                ],
                10
            ),
            vec![
                sample(&["bob"], 3),
                sample(&["alice"], 2),
                sample(&["carol"], 1)
            ]
        );
    }

    #[test]
    fn at_most_n_are_returned_and_n_of_zero_is_none() {
        let alerts: &[&[&str]] = &[&["a"], &["a"], &["b"], &["c"]];
        assert_eq!(tally(alerts, 1), vec![sample(&["a"], 2)]);
        assert_eq!(tally(alerts, 2).len(), 2);
        assert_eq!(tally(alerts, 0), Vec::new());
        assert_eq!(tally(alerts, 99).len(), 3);
    }

    #[test]
    fn equal_counts_are_ordered_by_key_not_by_arrival() {
        let expected = vec![sample(&["a"], 1), sample(&["b"], 1), sample(&["c"], 1)];
        assert_eq!(tally(&[&["b"], &["a"], &["c"]], 3), expected);
        assert_eq!(tally(&[&["c"], &["a"], &["b"]], 3), expected);
        // The cut falls on the same key whatever the order.
        assert_eq!(
            tally(&[&["b"], &["a"], &["c"]], 2),
            tally(&[&["c"], &["a"], &["b"]], 2)
        );
        // A key is compared by its values in order, multi-byte text included.
        assert_eq!(
            tally(&[&["é", "x"], &["e", "z"], &["e", "y"]], 3),
            vec![
                sample(&["e", "y"], 1),
                sample(&["e", "z"], 1),
                sample(&["é", "x"], 1)
            ]
        );
    }

    #[test]
    fn a_key_is_its_whole_tuple_of_values() {
        assert_eq!(
            tally(&[&["a", "x"], &["a", "y"], &["a", "x"]], 5),
            vec![sample(&["a", "x"], 2), sample(&["a", "y"], 1)]
        );
    }

    #[test]
    fn an_alert_with_no_key_is_nobodys() {
        assert_eq!(tally(&[&[], &["a"], &[]], 5), vec![sample(&["a"], 1)]);
        assert_eq!(tally(&[&[]], 5), Vec::new());
        assert_eq!(tally(&[], 5), Vec::new());
    }

    #[test]
    fn many_distinct_keys_are_all_counted_exactly() {
        let keys: Vec<Vec<String>> = (0..20_000)
            .map(|n| vec![format!("k{:05}", n % 15_000)])
            .collect();
        let got = top(keys.iter().map(Vec::as_slice), 3);
        // The 5,000 keys seen twice come first, the first of them by value.
        assert_eq!(got.len(), 3);
        assert_eq!(got[0], sample(&["k00000"], 2));
        assert_eq!(got[2], sample(&["k00002"], 2));
    }
}
