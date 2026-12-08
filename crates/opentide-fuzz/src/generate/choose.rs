//! [`choose!`]: a generator's choice between alternatives, and the census that
//! holds every alternative to being written.
//!
//! A generator is mostly choices: "a field, a word, a quoted name or a
//! parameter". Written as `match draw.below(4) { 0 => …, 1 => …, _ => … }`, a
//! choice gives cargo-mutants one mutant per arm (`delete match arm 1`), and
//! no test of what the generator writes notices one: without the arm, the
//! draw falls to the wildcard, which still writes a valid query. The
//! nightly filed 258 survivors in the generators by 2026-12-08, 136 of them a
//! deleted arm or a guard set to `true` or `false`.
//!
//! [`choose!`] makes the same choice from the same bytes, and in a test build
//! records which arm each site took. A census test ([`census`]) draws a range
//! of seeds and asserts that every arm of every site in a file was taken: one
//! test holds every choice of a generator, an arm that can never be reached
//! (a weight of `0`, a guard that never holds, a site no draw gets to) fails
//! it, and no test has to be written per arm.
//!
//! cargo-mutants does not mutate inside a macro's arguments, so an arm is kept
//! to an expression that makes its text (a `format!`, a call); a condition or
//! a loop goes in a named function, which is mutated, and tested, as any other.

use crate::generate::Draw;

/// The index of the alternative a draw of `weights` takes: the item
/// [`weighted`](crate::generate::query::combine::weighted) would return, from
/// the same bytes (one `below(total)`). With every weight `0`, the first.
pub fn index(draw: &mut Draw<'_, '_>, weights: &[u32]) -> usize {
    let total: usize = weights.iter().map(|weight| *weight as usize).sum();
    if total == 0 {
        return 0;
    }
    let mut at = draw.below(total);
    for (slot, weight) in weights.iter().enumerate() {
        let weight = *weight as usize;
        if at < weight {
            return slot;
        }
        at -= weight;
    }
    weights.len() - 1
}

/// One choice between alternatives, from the bytes of `draw`.
///
/// ```text
/// choose!(self.d;
///     12 => self.field_name(),            // weight, then the alternative
///     2 if self.depth.enter() => self.nested(),
///     else 1 => self.parameter(),         // the last: where a false guard falls
/// )
/// ```
///
/// The same as `match *weighted(&mut d, &[(12, 0), (2, 1), (1, 2)]) { 0 => …,
/// 1 if … => …, _ => … }`, and so as `match d.below(n)` when each weight is one
/// slot of `n`: the draw reads the same bytes, a guard is evaluated only for the
/// alternative drawn, and when it does not hold the last alternative is taken.
/// The last has no guard. In a test build, the site and the alternative taken
/// go to the [`census`].
#[macro_export]
macro_rules! choose {
    ($draw:expr; $($weight:literal $(if $guard:expr)? => $arm:expr,)* else $last_weight:literal => $last:expr $(,)?) => {{
        const WEIGHTS: &[u32] = &[$($weight,)* $last_weight];
        let site = concat!(file!(), ":", line!(), ":", column!());
        let mut at = $crate::generate::choose::index(&mut $draw, WEIGHTS);
        let mut slot = 0usize;
        'chosen: {
            $(
                if at == slot {
                    if true $(&& $guard)? {
                        $crate::generate::choose::taken(site, slot, WEIGHTS.len());
                        break 'chosen $arm;
                    }
                    at = WEIGHTS.len() - 1;
                }
                slot += 1;
            )*
            let _ = (slot, at);
            $crate::generate::choose::taken(site, WEIGHTS.len() - 1, WEIGHTS.len());
            $last
        }
    }};
}

/// A dispatch on a name drawn earlier (a command from a weighted table, say),
/// recorded as [`choose!`] is.
///
/// ```text
/// dispatch!(pick;
///     "eval" => self.eval(),
///     "uri_parts" | "registered_domain" => self.parts(pick),
///     else => self.where_(),              // any other name
/// )
/// ```
///
/// The same as `match pick { "eval" => …, "uri_parts" | … => …, _ => … }`. Each
/// arm is an alternative of the census, the `else` the last.
#[macro_export]
macro_rules! dispatch {
    ($value:expr; $($($key:literal)|+ => $arm:expr,)* else => $last:expr $(,)?) => {{
        let site = concat!(file!(), ":", line!(), ":", column!());
        let arms = 1usize $(+ { let _ = stringify!($arm); 1usize })*;
        let value: &str = $value;
        let mut slot = 0usize;
        'chosen: {
            $(
                if $(value == $key)||+ {
                    $crate::generate::choose::taken(site, slot, arms);
                    break 'chosen $arm;
                }
                slot += 1;
            )*
            $crate::generate::choose::taken(site, slot, arms);
            $last
        }
    }};
}

/// Records, in a test build, that `site` took alternative `arm` of `arms`.
#[inline]
pub fn taken(site: &'static str, arm: usize, arms: usize) {
    #[cfg(test)]
    census::record(site, arm, arms);
    #[cfg(not(test))]
    let _ = (site, arm, arms);
}

/// What the choice sites took while a closure ran (test builds only).
#[cfg(test)]
pub mod census {
    use std::cell::RefCell;
    use std::collections::{BTreeMap, BTreeSet};

    /// Each site (`file:line:column`), with how many alternatives it has and
    /// those taken.
    pub type Taken = BTreeMap<&'static str, (usize, BTreeSet<usize>)>;

    thread_local! {
        static TAKEN: RefCell<Option<Taken>> = const { RefCell::new(None) };
    }

    pub(super) fn record(site: &'static str, arm: usize, arms: usize) {
        TAKEN.with(|taken| {
            if let Some(taken) = taken.borrow_mut().as_mut() {
                taken
                    .entry(site)
                    .or_insert_with(|| (arms, BTreeSet::new()))
                    .1
                    .insert(arm);
            }
        });
    }

    /// Runs `draws` and returns what every site it reached took.
    pub fn take(draws: impl FnOnce()) -> Taken {
        TAKEN.with(|taken| *taken.borrow_mut() = Some(Taken::new()));
        draws();
        TAKEN.with(|taken| taken.borrow_mut().take().unwrap_or_default())
    }

    /// Asserts that `draws` reached every `choose!` of `source` (the text of
    /// the file `file`, as `include_str!` reads it) and took each of its
    /// alternatives. The panic names each alternative never taken and each
    /// site never reached, by line.
    pub fn assert_every_alternative(file: &str, source: &str, draws: impl FnOnce()) {
        let taken = take(draws);
        let here: Vec<(&str, &(usize, BTreeSet<usize>))> = taken
            .iter()
            .filter_map(|(site, arms)| Some((site.strip_prefix(file)?.strip_prefix(':')?, arms)))
            .collect();
        let mut missing = Vec::new();
        for (site, (arms, seen)) in &here {
            for arm in 0..*arms {
                if !seen.contains(&arm) {
                    missing.push(format!("{file}:{site}: alternative {arm} of {arms}"));
                }
            }
        }
        let written = sites(source);
        let reached: BTreeSet<usize> = here
            .iter()
            .filter_map(|(site, _)| site.split(':').next()?.parse().ok())
            .collect();
        for line in written.difference(&reached) {
            missing.push(format!("{file}:{line}: a choose! no draw reached"));
        }
        assert!(
            missing.is_empty(),
            "never taken over the census's draws:\n{}",
            missing.join("\n")
        );
    }

    /// The lines (from 1) on which `source` invokes `choose!`, outside comments.
    pub fn sites(source: &str) -> BTreeSet<usize> {
        source
            .lines()
            .enumerate()
            .filter(|(_, line)| {
                let code = line.split("//").next().unwrap_or_default();
                code.contains("choose!(") || code.contains("dispatch!(")
            })
            .map(|(at, _)| at + 1)
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use arbitrary::Unstructured;

    use super::census;
    use crate::generate::Draw;
    use crate::generate::query::combine::weighted;

    /// Buffers of every byte, so that every draw of a small range is seen.
    fn every_byte() -> impl Iterator<Item = Vec<u8>> {
        (0..=255u8).map(|byte| vec![byte; 8])
    }

    #[test]
    fn index_reads_the_same_bytes_as_weighted_and_returns_its_position() {
        let weights = [3u32, 1, 2, 5];
        let items = [(3u32, 0usize), (1, 1), (2, 2), (5, 3)];
        for bytes in every_byte() {
            let (mut a, mut b) = (Unstructured::new(&bytes), Unstructured::new(&bytes));
            let mut first = Draw::new(&mut a);
            let mut second = Draw::new(&mut b);
            assert_eq!(
                super::index(&mut first, &weights),
                *weighted(&mut second, &items)
            );
            assert_eq!(first.remaining(), second.remaining(), "one draw each");
        }
    }

    #[test]
    fn index_of_no_weight_is_the_first_and_reads_nothing() {
        let bytes = [7u8; 4];
        let mut u = Unstructured::new(&bytes);
        let mut draw = Draw::new(&mut u);
        assert_eq!(super::index(&mut draw, &[0, 0, 0]), 0);
        assert_eq!(draw.remaining(), 4);
    }

    #[test]
    fn index_takes_each_position_its_weights_give() {
        // `below(6)` over [1, 2, 3]: 0 → 0, 1..=2 → 1, 3..=5 → 2.
        let mut seen = [0usize; 3];
        for bytes in every_byte() {
            let mut u = Unstructured::new(&bytes);
            let mut draw = Draw::new(&mut u);
            seen[super::index(&mut draw, &[1, 2, 3])] += 1;
        }
        assert!(seen.iter().all(|n| *n > 0), "{seen:?}");
        assert!(seen[0] < seen[1] && seen[1] < seen[2], "{seen:?}");
    }

    /// The `match` a `choose!` stands for.
    fn by_match(draw: &mut Draw<'_, '_>, allow: bool) -> &'static str {
        match draw.below(6) {
            0 => "zero",
            1 if allow => "guarded",
            2 | 3 => "two or three",
            _ => "rest",
        }
    }

    fn by_choose(draw: &mut Draw<'_, '_>, allow: bool) -> &'static str {
        crate::choose!(*draw;
            1 => "zero",
            1 if allow => "guarded",
            2 => "two or three",
            else 2 => "rest",
        )
    }

    #[test]
    fn a_choice_is_the_match_it_stands_for_guards_included() {
        for allow in [true, false] {
            for bytes in every_byte() {
                let (mut a, mut b) = (Unstructured::new(&bytes), Unstructured::new(&bytes));
                let mut first = Draw::new(&mut a);
                let mut second = Draw::new(&mut b);
                assert_eq!(
                    by_match(&mut first, allow),
                    by_choose(&mut second, allow),
                    "{bytes:?} allow={allow}"
                );
                assert_eq!(first.remaining(), second.remaining());
            }
        }
    }

    #[test]
    fn a_guard_is_evaluated_only_for_the_alternative_drawn() {
        let mut evaluated = 0;
        for bytes in every_byte() {
            let mut u = Unstructured::new(&bytes);
            let mut draw = Draw::new(&mut u);
            let drawn = super::index(&mut Draw::new(&mut Unstructured::new(&bytes)), &[1, 1, 1]);
            let mut guard = || {
                evaluated += 1;
                false
            };
            let text = crate::choose!(draw;
                1 => "a",
                1 if guard() => "b",
                else 1 => "c",
            );
            // A false guard falls to the last alternative.
            assert_eq!(text, if drawn == 0 { "a" } else { "c" });
        }
        let drawn_second = every_byte()
            .filter(|bytes| {
                super::index(&mut Draw::new(&mut Unstructured::new(bytes)), &[1, 1, 1]) == 1
            })
            .count();
        assert_eq!(evaluated, drawn_second);
    }

    #[test]
    fn the_census_records_each_alternative_taken_and_names_the_rest() {
        fn three(draw: &mut Draw<'_, '_>, last: bool) -> u8 {
            crate::choose!(*draw;
                1 => 0,
                1 if last => 1,
                else 1 => 2,
            )
        }
        let taken = census::take(|| {
            for bytes in every_byte() {
                three(&mut Draw::new(&mut Unstructured::new(&bytes)), false);
            }
        });
        let (arms, seen) = taken.values().next().expect("one site");
        assert_eq!(taken.len(), 1);
        assert_eq!(*arms, 3);
        assert_eq!(seen.iter().copied().collect::<Vec<_>>(), [0, 2]);

        // Nothing is recorded outside `take`.
        three(&mut Draw::new(&mut Unstructured::new(&[1])), true);
        assert!(census::take(|| {}).is_empty());
    }

    #[test]
    fn the_census_assertion_fails_on_an_alternative_never_taken_or_a_site_never_reached() {
        fn two(draw: &mut Draw<'_, '_>) -> u8 {
            crate::choose!(*draw; 1 => 0, else 0 => 1)
        }
        let source = include_str!("choose.rs");
        let failure = std::panic::catch_unwind(|| {
            census::assert_every_alternative(file!(), source, || {
                for bytes in every_byte() {
                    two(&mut Draw::new(&mut Unstructured::new(&bytes)));
                }
            });
        })
        .expect_err("alternative 1 has no weight, and the other sites of this file are not drawn");
        let message = failure
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(message.contains("alternative 1 of 2"), "{message}");
        assert!(message.contains("a choose! no draw reached"), "{message}");
    }

    fn by_name(name: &str) -> u8 {
        crate::dispatch!(name;
            "a" => 1,
            "b" | "c" => 2,
            else => 3,
        )
    }

    #[test]
    fn a_dispatch_is_the_match_it_stands_for_and_records_its_arm() {
        let taken = census::take(|| {
            assert_eq!(["a", "b", "c", "d", ""].map(by_name), [1, 2, 2, 3, 3]);
        });
        let (arms, seen) = taken.values().next().expect("one site");
        assert_eq!(taken.len(), 1);
        assert_eq!(*arms, 3);
        assert_eq!(seen.iter().copied().collect::<Vec<_>>(), [0, 1, 2]);

        let taken = census::take(|| {
            by_name("c");
        });
        let (_, seen) = taken.values().next().expect("one site");
        assert_eq!(seen.iter().copied().collect::<Vec<_>>(), [1]);
    }

    #[test]
    fn sites_are_the_lines_that_invoke_the_macro_outside_comments() {
        let source = "a\n  choose!(d; 1 => x, else 1 => y)\n// choose!(no)\nb // choose!(no)\nlet v = choose!(\ndispatch!(n;\n";
        assert_eq!(
            census::sites(source).into_iter().collect::<Vec<_>>(),
            [2, 5, 6]
        );
    }
}
