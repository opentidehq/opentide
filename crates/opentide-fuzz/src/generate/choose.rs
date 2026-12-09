//! [`choose!`](crate::choose!): a generator's choice between alternatives, and the census that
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
//! [`choose!`](crate::choose!) makes the same choice from the same bytes, and in a test build
//! records which arm each site took, and each guard both ways. A census test
//! (`census`) draws a range of seeds and asserts that every arm of every site
//! in a file was taken and every guard was seen holding and failing: one test
//! holds every choice of a generator. An arm that can never be reached (a weight
//! of `0`, a guard that never holds, a site no draw gets to) fails it, and so
//! does a guard that always holds (one mutated to `true`, or a condition that
//! no longer depends on anything); no test has to be written per arm. Every
//! file of `generate/` that makes a choice has its census test
//! (`every_file_that_chooses_has_a_census`).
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
    // `at` is below the sum of the weights, so a slot always takes it: the
    // fallback is never reached.
    weights
        .iter()
        .position(|weight| {
            let weight = *weight as usize;
            at.checked_sub(weight).map(|rest| at = rest).is_none()
        })
        .unwrap_or_default()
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
/// The last has no guard. In a test build, the site, the alternative taken and
/// each guard's outcome go to the `census`.
///
/// A false guard goes to the *last* alternative, where a `match` goes to the
/// next arm whose pattern takes the value: the two agree only when no later
/// arm but the last takes the guarded arm's draw. Converting a `match` whose
/// later arms overlap a guarded one (`1 if a => …, 1 | 2 => …, _ => …`) needs
/// those arms reordered, or the bytes it writes change: check each guarded
/// site, and digest the generator's output before and after.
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
                    if true $(&& $crate::generate::choose::guard(site, slot, WEIGHTS.len(), $guard))? {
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
/// recorded as [`choose!`](crate::choose!) is.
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

/// Records, in a test build, whether the guard of alternative `arm` of `site`
/// held; returns `held`.
#[inline]
#[must_use]
pub fn guard(site: &'static str, arm: usize, arms: usize, held: bool) -> bool {
    #[cfg(test)]
    census::record_guard(site, arm, arms, held);
    #[cfg(not(test))]
    let _ = (site, arm, arms);
    held
}

/// What the choice sites took while a closure ran (test builds only).
#[cfg(test)]
pub mod census {
    use std::cell::RefCell;
    use std::collections::{BTreeMap, BTreeSet};

    /// What one site did: how many alternatives it has, those taken, and for
    /// each guarded alternative whether its guard was seen holding and failing.
    #[derive(Debug, Default)]
    pub struct Site {
        /// How many alternatives the site has.
        pub arms: usize,
        /// The alternatives taken.
        pub seen: BTreeSet<usize>,
        /// Each guarded alternative: `[held, failed]`.
        pub guards: BTreeMap<usize, [bool; 2]>,
    }

    /// Each site (`file:line:column`) and what it did.
    pub type Taken = BTreeMap<&'static str, Site>;

    thread_local! {
        static TAKEN: RefCell<Option<Taken>> = const { RefCell::new(None) };
    }

    fn with_site(site: &'static str, arms: usize, then: impl FnOnce(&mut Site)) {
        TAKEN.with(|taken| {
            if let Some(taken) = taken.borrow_mut().as_mut() {
                let entry = taken.entry(site).or_default();
                entry.arms = arms;
                then(entry);
            }
        });
    }

    pub(super) fn record(site: &'static str, arm: usize, arms: usize) {
        with_site(site, arms, |entry| {
            entry.seen.insert(arm);
        });
    }

    pub(super) fn record_guard(site: &'static str, arm: usize, arms: usize, held: bool) {
        with_site(site, arms, |entry| {
            entry.guards.entry(arm).or_default()[usize::from(!held)] = true;
        });
    }

    /// Runs `draws` and returns what every site it reached did.
    pub fn take(draws: impl FnOnce()) -> Taken {
        TAKEN.with(|taken| *taken.borrow_mut() = Some(Taken::new()));
        draws();
        TAKEN.with(|taken| taken.borrow_mut().take().unwrap_or_default())
    }

    /// What a census's draws wrote, folded into one number: FNV-1a (64 bits)
    /// over each text's length and bytes, the same on every platform and
    /// toolchain. A census pins it, so that a change to what a generator writes
    /// fails a test even where no test reads that text: a mutant (cargo-mutants
    /// replacing a function's body, an operator, a condition) or an edit made by
    /// mistake.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Written {
        digest: u64,
        texts: usize,
    }

    impl Default for Written {
        fn default() -> Self {
            Self {
                digest: 0xcbf2_9ce4_8422_2325,
                texts: 0,
            }
        }
    }

    impl Written {
        /// Folds in what `value` is, as `{:?}` writes it: a string's text
        /// (escaped), a generated workspace's every field.
        pub fn add(&mut self, value: &impl std::fmt::Debug) {
            let text = format!("{value:?}");
            let length = u64::try_from(text.len()).unwrap_or(u64::MAX);
            for byte in length.to_le_bytes().iter().chain(text.as_bytes()) {
                self.digest ^= u64::from(*byte);
                self.digest = self.digest.wrapping_mul(0x0000_0100_0000_01b3);
            }
            self.texts += 1;
        }

        /// The digest of everything added.
        pub fn digest(self) -> u64 {
            self.digest
        }
    }

    /// The digest of what `draws` writes, for a test that pins its own.
    pub fn written(draws: impl FnOnce(&mut Written)) -> u64 {
        let mut written = Written::default();
        draws(&mut written);
        written.digest()
    }

    /// Asserts that `draws` reached every `choose!` and `dispatch!` of `source`
    /// (the text of the file `file`, as `include_str!` reads it), took each of
    /// their alternatives and saw each guard both hold and fail; then that what
    /// it wrote (each text it hands to [`Written::add`]) has the digest
    /// `pinned`. The panic names each alternative never taken, each guard seen
    /// one way only and each site never reached, by line, or the digest the
    /// draws wrote instead of the one pinned.
    pub fn assert_every_alternative(
        file: &str,
        source: &str,
        pinned: u64,
        draws: impl FnOnce(&mut Written),
    ) {
        let mut written = Written::default();
        let taken = take(|| draws(&mut written));
        let here: Vec<(&str, &Site)> = taken
            .iter()
            .filter_map(|(site, what)| Some((site.strip_prefix(file)?.strip_prefix(':')?, what)))
            .collect();
        let mut missing = Vec::new();
        let mut reached: BTreeMap<usize, usize> = BTreeMap::new();
        for (site, what) in &here {
            for arm in 0..what.arms {
                if !what.seen.contains(&arm) {
                    missing.push(format!("{file}:{site}: alternative {arm} of {}", what.arms));
                }
            }
            for (arm, [held, failed]) in &what.guards {
                for (seen, how) in [(held, "held"), (failed, "failed")] {
                    if !seen {
                        missing.push(format!(
                            "{file}:{site}: the guard of alternative {arm} never {how}"
                        ));
                    }
                }
            }
            if let Some(line) = site.split(':').next().and_then(|line| line.parse().ok()) {
                *reached.entry(line).or_default() += 1;
            }
        }
        for (line, written) in sites(source) {
            let got = reached.get(&line).copied().unwrap_or_default();
            if got < written {
                missing.push(format!(
                    "{file}:{line}: {} of {written} choose!/dispatch! no draw reached",
                    written - got
                ));
            }
        }
        assert!(
            missing.is_empty(),
            "never taken over the census's draws:\n{}",
            missing.join("\n")
        );
        assert!(
            written.texts > 0,
            "{file}: the census's draws wrote nothing to pin"
        );
        assert!(
            written.digest() == pinned,
            "{file}: the census's draws wrote something else: digest {:#018x}, pinned {pinned:#018x}.\n\
             The digest pins what the generator writes, so that a change no other test reads \
             fails a test (a mutant, an edit made by mistake). If the change is meant, pin \
             {:#018x} in this file's census.",
            written.digest(),
            written.digest()
        );
    }

    /// The lines (from 1) on which `source` invokes `choose!` or `dispatch!`,
    /// each with how many times; comments, strings and character literals are
    /// not code.
    pub fn sites(source: &str) -> BTreeMap<usize, usize> {
        let mut sites = BTreeMap::new();
        for (at, line) in code(source).lines().enumerate() {
            let count = line.matches("choose!(").count() + line.matches("dispatch!(").count();
            if count > 0 {
                sites.insert(at + 1, count);
            }
        }
        sites
    }

    /// `source` with each comment, string and character literal blanked to
    /// spaces, line breaks kept. Raw strings are read as plain ones.
    pub fn code(source: &str) -> String {
        #[derive(Clone, Copy, PartialEq)]
        enum In {
            Code,
            Line,
            Block,
            Str,
        }
        let chars: Vec<char> = source.chars().collect();
        let mut out = String::with_capacity(source.len());
        let mut state = In::Code;
        let mut at = 0;
        while let Some(&c) = chars.get(at) {
            let next = chars.get(at + 1).copied();
            let (keep, step, then) = match (state, c, next) {
                (_, '\n', _) if state == In::Line => (false, 1, In::Code),
                (In::Code, '/', Some('/')) => (false, 2, In::Line),
                (In::Code, '/', Some('*')) => (false, 2, In::Block),
                (In::Code, '"', _) => (false, 1, In::Str),
                // A character literal: `'x'` or `'\x'`; any other `'` is a lifetime.
                (In::Code, '\'', Some('\\')) if chars.get(at + 3) == Some(&'\'') => {
                    (false, 4, In::Code)
                }
                (In::Code, '\'', Some(_)) if chars.get(at + 2) == Some(&'\'') => {
                    (false, 3, In::Code)
                }
                (In::Code, _, _) => (true, 1, In::Code),
                (In::Block, '*', Some('/')) => (false, 2, In::Code),
                (In::Str, '\\', Some(_)) => (false, 2, In::Str),
                (In::Str, '"', _) => (false, 1, In::Code),
                _ => (false, 1, state),
            };
            for skipped in chars.iter().skip(at).take(step) {
                out.push(if keep || *skipped == '\n' {
                    *skipped
                } else {
                    ' '
                });
            }
            at += step;
            state = then;
        }
        out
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
        let site = taken.values().next().expect("one site");
        assert_eq!(taken.len(), 1);
        assert_eq!(site.arms, 3);
        assert_eq!(site.seen.iter().copied().collect::<Vec<_>>(), [0, 2]);
        // The guard of alternative 1 was drawn, and never held.
        assert_eq!(
            site.guards.iter().collect::<Vec<_>>(),
            [(&1, &[false, true])]
        );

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
            census::assert_every_alternative(file!(), source, 0, |written| {
                for bytes in every_byte() {
                    written.add(&two(&mut Draw::new(&mut Unstructured::new(&bytes))));
                }
            });
        })
        .expect_err("alternative 1 has no weight, and the other sites of this file are not drawn");
        let message = failure
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(message.contains("alternative 1 of 2"), "{message}");
        assert!(
            message.contains("choose!/dispatch! no draw reached"),
            "{message}"
        );
    }

    /// The census asserts each guard both ways: one that always holds (a
    /// condition mutated to `true`) fails it as one that never does.
    #[test]
    fn the_census_assertion_fails_on_a_guard_seen_one_way_only() {
        fn guarded(draw: &mut Draw<'_, '_>, allow: bool) -> u8 {
            crate::choose!(*draw; 1 => 0, 1 if allow => 1, else 1 => 2)
        }
        let line = line!() - 2;
        let source = "\n".repeat(line as usize - 1) + "crate::choose!(";
        let draws = |allows: &'static [bool]| {
            move |written: &mut census::Written| {
                for allow in allows {
                    for bytes in every_byte() {
                        written.add(&guarded(
                            &mut Draw::new(&mut Unstructured::new(&bytes)),
                            *allow,
                        ));
                    }
                }
            }
        };
        let run = |allows: &'static [bool]| {
            let source = source.clone();
            let pinned = census::written(draws(allows));
            std::panic::catch_unwind(move || {
                census::assert_every_alternative(file!(), &source, pinned, draws(allows));
            })
        };
        run(&[true, false]).expect("every alternative, the guard both ways");
        let message = |allows| {
            run(allows)
                .expect_err("the guard is seen one way only")
                .downcast_ref::<String>()
                .cloned()
                .unwrap_or_default()
        };
        let always = message(&[true]);
        assert!(
            always.contains("the guard of alternative 1 never failed"),
            "{always}"
        );
        let never = message(&[false]);
        assert!(
            never.contains("the guard of alternative 1 never held"),
            "{never}"
        );
        assert!(never.contains("alternative 1 of 3"), "{never}");
    }

    /// Two choices on one line are two sites: the census sees one never reached.
    #[test]
    fn the_census_counts_each_choice_of_a_line() {
        fn first(draw: &mut Draw<'_, '_>) -> u8 {
            crate::choose!(*draw; 1 => 0, else 1 => 1)
        }
        let line = line!() - 2;
        let one = "\n".repeat(line as usize - 1) + "crate::choose!(";
        let draws = |written: &mut census::Written| {
            for bytes in every_byte() {
                written.add(&first(&mut Draw::new(&mut Unstructured::new(&bytes))));
            }
        };
        let pinned = census::written(draws);
        census::assert_every_alternative(file!(), &one, pinned, draws);
        let two = one.clone() + " choose!(";
        let failure = std::panic::catch_unwind(|| {
            census::assert_every_alternative(file!(), &two, pinned, draws);
        })
        .expect_err("the second choice of the line is never reached");
        let message = failure
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            message.contains(&format!(":{line}: 1 of 2 choose!/dispatch!")),
            "{message}"
        );
    }

    /// FNV-1a of `[3, 0, 0, 0, 0, 0, 0, 0]` and `"a"` (quotes included, as `{:?}` writes a string).
    const DIGEST_OF_A: u64 = 0xd406_5cd3_7f0b_54af;
    /// FNV-1a of `[1, 0, 0, 0, 0, 0, 0, 0]` and `7`.
    const DIGEST_OF_7: u64 = 0x529a_1bdc_8ff5_16c9;

    /// The digest is FNV-1a over each text's length (eight bytes, little
    /// endian) and bytes, as `{:?}` writes it: these numbers are the same on
    /// every platform, so a census pinned on Linux holds on Windows too.
    #[test]
    fn the_digest_of_what_is_written_is_fixed_and_tells_texts_apart() {
        assert_eq!(census::written(|_| {}), 0xcbf2_9ce4_8422_2325);
        assert_eq!(census::written(|w| w.add(&"a")), DIGEST_OF_A);
        assert_eq!(census::written(|w| w.add(&7u8)), DIGEST_OF_7);
        // The order, the split between texts and their number all count.
        let ab = census::written(|w| {
            w.add(&"a");
            w.add(&"b");
        });
        let ba = census::written(|w| {
            w.add(&"b");
            w.add(&"a");
        });
        let joined = census::written(|w| w.add(&"ab"));
        assert_ne!(ab, ba);
        assert_ne!(ab, joined);
        assert_ne!(
            DIGEST_OF_A,
            census::written(|w| {
                w.add(&"a");
                w.add(&"");
            })
        );
    }

    /// A census whose draws write something else than it pins fails, and names
    /// the digest to pin; one whose draws write nothing fails too.
    #[test]
    fn the_census_assertion_fails_on_a_digest_other_than_the_pinned_one() {
        fn first(draw: &mut Draw<'_, '_>) -> u8 {
            crate::choose!(*draw; 1 => 0, else 1 => 1)
        }
        let line = line!() - 2;
        let source = "\n".repeat(line as usize - 1) + "crate::choose!(";
        let draws = |written: &mut census::Written| {
            for bytes in every_byte() {
                written.add(&first(&mut Draw::new(&mut Unstructured::new(&bytes))));
            }
        };
        let pinned = census::written(draws);
        census::assert_every_alternative(file!(), &source, pinned, draws);
        let message = |pinned: u64, draws: &dyn Fn(&mut census::Written)| {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                census::assert_every_alternative(file!(), &source, pinned, draws);
            }))
            .expect_err("the census fails")
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default()
        };
        let other = message(pinned ^ 1, &draws);
        assert!(
            other.contains(&format!(
                "digest {pinned:#018x}, pinned {:#018x}",
                pinned ^ 1
            )),
            "{other}"
        );
        assert!(other.contains(&format!("pin {pinned:#018x}")), "{other}");
        let nothing = message(census::written(|_| {}), &|_| {
            for bytes in every_byte() {
                first(&mut Draw::new(&mut Unstructured::new(&bytes)));
            }
        });
        assert!(nothing.contains("wrote nothing to pin"), "{nothing}");
    }

    /// Every file of `generate/` that makes a choice runs a census over it.
    #[test]
    fn every_file_that_chooses_has_a_census() {
        fn files(dir: &std::path::Path, into: &mut Vec<std::path::PathBuf>) {
            let entries = std::fs::read_dir(dir).expect("generate/ is readable");
            for entry in entries {
                let path = entry.expect("an entry").path();
                if path.is_dir() {
                    files(&path, into);
                } else if path.extension().is_some_and(|ext| ext == "rs") {
                    into.push(path);
                }
            }
        }
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/generate");
        let mut all = Vec::new();
        files(&root, &mut all);
        let mut without = Vec::new();
        let mut with = 0;
        for path in all {
            if path.ends_with("choose.rs") {
                continue;
            }
            let source = std::fs::read_to_string(&path).expect("a source file");
            if census::sites(&source).is_empty() {
                continue;
            }
            with += 1;
            // Called from code, not named in a comment or a string.
            if !census::code(&source).contains("census::assert_every_alternative(") {
                without.push(path.display().to_string());
            }
        }
        assert!(with > 0, "no file of {} chooses", root.display());
        assert!(
            without.is_empty(),
            "choices with no census test: {without:?}"
        );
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
        let site = taken.values().next().expect("one site");
        assert_eq!(taken.len(), 1);
        assert_eq!(site.arms, 3);
        assert_eq!(site.seen.iter().copied().collect::<Vec<_>>(), [0, 1, 2]);
        assert!(site.guards.is_empty());

        let taken = census::take(|| {
            by_name("c");
        });
        let site = taken.values().next().expect("one site");
        assert_eq!(site.seen.iter().copied().collect::<Vec<_>>(), [1]);
    }

    #[test]
    fn sites_are_the_lines_that_invoke_the_macro_outside_comments_and_strings() {
        let source = concat!(
            "a\n",
            "  choose!(d; 1 => x, else 1 => y)\n",
            "// choose!(no)\n",
            "b // choose!(no)\n",
            "let v = choose!(\n",
            "dispatch!(n;\n",
            "/* choose!(no)\n",
            "choose!(no) */ x = choose!(d; 1 => a, else 1 => choose!(d; 1 => b, else 1 => c))\n",
            "let s = \"// choose!(no)\"; let c = '\"'; let l: &'a str = dispatch!(n; else => \"\");\n",
            "let e = \"\\\" choose!(no)\"; let q = '\\''; choose!(\n",
        );
        assert_eq!(
            census::sites(source).into_iter().collect::<Vec<_>>(),
            [(2, 1), (5, 1), (6, 1), (8, 2), (9, 1), (10, 1)]
        );
    }
}
