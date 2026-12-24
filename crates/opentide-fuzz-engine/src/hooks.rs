//! SanitizerCoverage's runtime, in Rust.
//!
//! A crate built with `-Cpasses=sancov-module` and the inline 8-bit counters and
//! compare tracing calls the `__sanitizer_cov_*` functions this module exports. The
//! engine is not instrumented (`xtask/src/fuzz/wrapper.rs` leaves it out), so a hook
//! never calls itself. Nothing here links C: this replaces what `libafl_targets`
//! would compile.
//!
//! Two things come out of the hooks:
//!
//! - the counter regions ([`regions`]): each instrumented module hands over the byte
//!   array its edges count into, which the engine's map observer reads;
//! - the comparison log ([`GlobalCmpLog`]): the operands of each comparison the target
//!   made, which CmpLog's input-to-state mutation reads.

use libafl::Error;
use libafl::observers::cmp::{CmpMap, CmpValues};
use libafl_bolts::HasLen;
use std::sync::atomic::{
    AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering::Relaxed,
};
use std::sync::{Mutex, PoisonError};

/// How many comparisons one execution logs; the rest are dropped.
pub const LOG_CAPACITY: usize = 1 << 14;

/// The most case values a switch table may claim: the words of `count + 2` entries must fit
/// in `isize::MAX` bytes, the bound `slice::from_raw_parts` states.
const MAX_CASES: usize = isize::MAX as usize / size_of::<u64>() - 2;

/// How many entries one comparison "site" may log between two clears, unless told otherwise.
///
/// LLVM's hooks name no call site, so a site is stood in for by what repeats at one: the constant
/// of a constant comparison (a switch logs every case's constant at every call, and a hot
/// `x == CONST` in a loop logs the same constant with a different `x` each time), or the pair of
/// operands of any other. 0 is no bound.
pub const DEFAULT_PER_SITE: u8 = 4;

/// The sites the bound tells apart; a collision shares one site's allowance.
const SITES: usize = 1 << 11;

/// The bit of an entry's width byte that says the left operand is a compile-time
/// constant (`__sanitizer_cov_trace_const_cmp*`, the switch's cases).
const CONSTANT: u8 = 0x10;

/// The operands of up to `N` comparisons, written from the hooks.
///
/// Writers race on the position counter only; each entry belongs to one writer. The
/// engine reads after the target returns, on the thread that ran it.
pub struct CmpLog<const N: usize> {
    next: AtomicUsize,
    left: [AtomicU64; N],
    right: [AtomicU64; N],
    /// The operands' width in bytes (1, 2, 4 or 8), with [`CONSTANT`] set for a constant.
    width: [AtomicU8; N],
    /// Entries a site may log (0: no bound).
    per_site: AtomicU8,
    /// Whether comparisons are logged at all; off, CmpLog has nothing to replace.
    enabled: AtomicBool,
    /// Which clear the allowances below belong to.
    generation: AtomicU32,
    /// Per site: the generation (high 32 bits), a tag of the site's key (next 16) and the entries
    /// it has logged since (low 16).
    sites: [AtomicU64; SITES],
}

/// One logged comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Entry {
    /// The left operand.
    pub left: u64,
    /// The right operand.
    pub right: u64,
    /// The operands' width in bytes: 1, 2, 4 or 8.
    pub width: u8,
    /// Whether the left operand is a constant.
    pub left_is_constant: bool,
}

impl<const N: usize> CmpLog<N> {
    /// An empty log.
    #[must_use]
    pub const fn new() -> Self {
        Self::starting(true)
    }

    /// An empty log that records at once, or only once it is turned on.
    const fn starting(on: bool) -> Self {
        Self {
            next: AtomicUsize::new(0),
            left: [const { AtomicU64::new(0) }; N],
            right: [const { AtomicU64::new(0) }; N],
            width: [const { AtomicU8::new(0) }; N],
            per_site: AtomicU8::new(DEFAULT_PER_SITE),
            enabled: AtomicBool::new(on),
            generation: AtomicU32::new(1),
            sites: [const { AtomicU64::new(0) }; SITES],
        }
    }

    /// Sets how many entries a site may log between clears (0: no bound).
    pub fn set_per_site(&self, most: u8) {
        self.per_site.store(most, Relaxed);
    }

    /// Turns the logging on or off; off, [`record`](Self::record) drops every comparison.
    pub fn set_enabled(&self, on: bool) {
        self.enabled.store(on, Relaxed);
    }

    /// Whether the site of this comparison has used its allowance; counts one otherwise.
    fn site_is_full(&self, left: u64, right: u64, width: u8, left_is_constant: bool) -> bool {
        let most = u64::from(self.per_site.load(Relaxed));
        if most == 0 {
            return false;
        }
        // A cheap mix of what stands for the site; the table is indexed by the low bits and
        // tagged with the next 16.
        let site = if left_is_constant {
            left ^ 0x9e37_79b9_7f4a_7c15
        } else {
            left.rotate_left(17) ^ right.wrapping_mul(0xff51_afd7_ed55_8ccd)
        };
        let key = (site ^ (site >> 29)).wrapping_mul(0xc4ce_b9fe_1a85_ec53)
            ^ u64::from(width)
            ^ u64::from(left_is_constant);
        let key = key ^ (key >> 32);
        let slot = &self.sites[usize::try_from(key).unwrap_or(0) % SITES];
        let tag = (key >> 12) & 0xffff;
        let generation = u64::from(self.generation.load(Relaxed));
        let seen = slot.load(Relaxed);
        let count = if seen >> 32 == generation && (seen >> 16) & 0xffff == tag {
            seen & 0xffff
        } else {
            0
        };
        if count >= most {
            return true;
        }
        slot.store(generation << 32 | tag << 16 | (count + 1), Relaxed);
        false
    }

    /// Records a comparison of `width` bytes. Equal operands teach the mutator
    /// nothing (the branch is already taken) and a width that is not 1, 2, 4 or 8 is
    /// not one LLVM emits; both are dropped, as are entries past the capacity.
    #[inline]
    pub fn record(&self, left: u64, right: u64, width: u8, left_is_constant: bool) {
        if !self.enabled.load(Relaxed)
            || left == right
            || !matches!(width, 1 | 2 | 4 | 8)
            // Past the capacity, and known to be: nothing is kept, so the site is not looked up.
            || self.next.load(Relaxed) > N
            || self.site_is_full(left, right, width, left_is_constant)
        {
            return;
        }
        let at = self.next.fetch_add(1, Relaxed);
        if at < N {
            self.left[at].store(left, Relaxed);
            self.right[at].store(right, Relaxed);
            let flag = if left_is_constant { CONSTANT } else { 0 };
            self.width[at].store(width | flag, Relaxed);
        }
    }

    /// How many entries the log holds.
    #[must_use]
    pub fn len(&self) -> usize {
        self.next.load(Relaxed).min(N)
    }

    /// The `index`th entry, or `None` past the end.
    #[must_use]
    pub fn entry(&self, index: usize) -> Option<Entry> {
        if index >= self.len() {
            return None;
        }
        let packed = self.width[index].load(Relaxed);
        Some(Entry {
            left: self.left[index].load(Relaxed),
            right: self.right[index].load(Relaxed),
            width: packed & !CONSTANT,
            left_is_constant: packed & CONSTANT != 0,
        })
    }

    /// How many entries the hooks tried to log since the last clear, up to the first one past
    /// the capacity: more than `N` says that some were dropped, not how many.
    #[must_use]
    pub fn attempts(&self) -> usize {
        self.next.load(Relaxed)
    }

    /// Empties the log for the next execution.
    pub fn clear(&self) {
        self.next.store(0, Relaxed);
        // The allowances restart: a new generation makes every site's count stale.
        self.generation.fetch_add(1, Relaxed);
    }
}

impl<const N: usize> Default for CmpLog<N> {
    fn default() -> Self {
        Self::new()
    }
}

impl Entry {
    /// The entry as LibAFL's mutators read it: the operands cut to their width.
    #[must_use]
    pub fn values(self) -> CmpValues {
        let konst = self.left_is_constant;
        // The casts below keep the low `width` bytes: that is the operand's value.
        #[expect(
            clippy::cast_possible_truncation,
            reason = "the operand is `width` bytes wide"
        )]
        match self.width {
            1 => CmpValues::U8((self.left as u8, self.right as u8, konst)),
            2 => CmpValues::U16((self.left as u16, self.right as u16, konst)),
            4 => CmpValues::U32((self.left as u32, self.right as u32, konst)),
            _ => CmpValues::U64((self.left, self.right, konst)),
        }
    }
}

/// The log the hooks write to. It records nothing but the runs whose log is read: the ones
/// LibAFL's tracing stage makes, one for each turn of a corpus entry, between the observer's
/// reset ([`start_log`]) and the end of the run ([`stop_log`]). Recording was 40% of the time
/// of a run on a large text, in every run, and such a run came near the time limit (#4664).
static LOG: CmpLog<LOG_CAPACITY> = CmpLog::starting(false);

/// Whether the runs whose log is read record one ([`set_cmplog`]).
static WANTED: AtomicBool = AtomicBool::new(true);

/// How full the log was when it was cleared, over every clear: the logs, the entries they held
/// and the logs that had dropped some.
static CLEARS: AtomicU64 = AtomicU64::new(0);
static ENTRIES: AtomicU64 = AtomicU64::new(0);
static OVERFLOWED: AtomicU64 = AtomicU64::new(0);

/// How many entries the comparison log holds now.
#[cfg(test)]
#[must_use]
pub fn log_len() -> usize {
    LOG.len()
}

/// Logs one comparison as the hooks do, for a test target that has no instrumented code.
#[cfg(test)]
pub fn log_comparison(left: u64, right: u64) {
    LOG.record(left, right, 8, false);
}

/// Empties the comparison log and has the next run record into it.
fn start_log() {
    LOG.clear();
    LOG.set_enabled(WANTED.load(Relaxed));
}

/// Ends the recording, at the end of every run: the log keeps what the run compared, and the
/// runs after it add nothing.
pub fn stop_log() {
    LOG.set_enabled(false);
}

/// Sets how many entries one comparison site may log between clears (0: no bound).
pub fn set_per_site(most: u8) {
    LOG.set_per_site(most);
}

/// Turns the comparison log on or off (on by default): with it off, CmpLog's input-to-state
/// replacement has no operands to work from, which is what `smoke` uses to show that it is
/// what solves `magic`.
pub fn set_cmplog(on: bool) {
    WANTED.store(on, Relaxed);
}

/// What the log held when it was cleared, summed: `(clears, entries, clears that dropped some)`.
#[must_use]
pub fn fill() -> (u64, u64, u64) {
    (
        CLEARS.load(Relaxed),
        ENTRIES.load(Relaxed),
        OVERFLOWED.load(Relaxed),
    )
}

/// The process-wide comparison log as a [`CmpMap`], for `StdCmpObserver`.
#[derive(Debug, Default, serde::Serialize, serde::Deserialize)]
pub struct GlobalCmpLog;

impl HasLen for GlobalCmpLog {
    fn len(&self) -> usize {
        LOG.len()
    }
}

impl CmpMap for GlobalCmpLog {
    fn len(&self) -> usize {
        LOG.len()
    }

    fn executions_for(&self, _index: usize) -> usize {
        1
    }

    fn usable_executions_for(&self, _index: usize) -> usize {
        1
    }

    fn values_of(&self, index: usize, _execution: usize) -> Option<CmpValues> {
        LOG.entry(index).map(Entry::values)
    }

    fn reset(&mut self) -> Result<(), Error> {
        CLEARS.fetch_add(1, Relaxed);
        ENTRIES.fetch_add(LOG.len() as u64, Relaxed);
        if LOG.attempts() > LOG_CAPACITY {
            OVERFLOWED.fetch_add(1, Relaxed);
        }
        start_log();
        Ok(())
    }
}

/// The counter regions the instrumented modules registered, as sorted,
/// non-overlapping `(address, length)` pairs.
///
/// A linker that merges every module's counters into one section gives each
/// module's constructor the same bounds, so the same region arrives once per module;
/// regions that overlap or touch are merged so no counter is read twice.
#[derive(Debug, Default)]
pub struct Regions(Mutex<Vec<(usize, usize)>>);

impl Regions {
    /// No regions.
    #[must_use]
    pub const fn new() -> Self {
        Self(Mutex::new(Vec::new()))
    }

    /// Adds `length` counters from `start`, merged with what it overlaps or touches.
    pub fn add(&self, start: usize, length: usize) {
        if length == 0 {
            return;
        }
        let end = start.saturating_add(length);
        let mut regions = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let (mut low, mut high) = (start, end);
        regions.retain(|&(at, len)| {
            let to = at + len;
            let joins = at <= high && low <= to;
            if joins {
                low = low.min(at);
                high = high.max(to);
            }
            !joins
        });
        let position = regions.partition_point(|&(at, _)| at < low);
        regions.insert(position, (low, high - low));
    }

    /// The regions so far, by address.
    #[must_use]
    pub fn snapshot(&self) -> Vec<(usize, usize)> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone()
    }

    /// How many counters the regions hold in all.
    #[must_use]
    pub fn counters(&self) -> usize {
        self.snapshot().iter().map(|&(_, length)| length).sum()
    }
}

static REGIONS: Regions = Regions::new();

/// The counter regions the instrumented code registered in this process.
#[must_use]
pub fn regions() -> &'static Regions {
    &REGIONS
}

/// Called once per instrumented module, before `main`, with its counters' bounds.
// SAFETY: a `no_mangle` symbol cannot clash with another: nothing else in the process defines a
// `__sanitizer_cov_*` name (no libFuzzer, no `libafl_targets`), and the signature is LLVM's.
#[unsafe(no_mangle)]
#[expect(
    unsafe_code,
    reason = "the symbol SanitizerCoverage's instrumented code calls: `no_mangle` is an unsafe attribute"
)]
pub extern "C" fn __sanitizer_cov_8bit_counters_init(start: *mut u8, stop: *mut u8) {
    let (start, stop) = (start as usize, stop as usize);
    if stop > start {
        REGIONS.add(start, stop - start);
    }
}

macro_rules! cmp_hook {
    ($($name:ident($ty:ty, $width:expr, $constant:expr);)*) => {$(
        // SAFETY: a `no_mangle` symbol cannot clash with another: nothing else in the process defines a
        // `__sanitizer_cov_*` name (no libFuzzer, no `libafl_targets`), and the signature is LLVM's.
        #[unsafe(no_mangle)]
        #[expect(unsafe_code, reason = "the symbol SanitizerCoverage's instrumented code calls: `no_mangle` is an unsafe attribute")]
        pub extern "C" fn $name(left: $ty, right: $ty) {
            LOG.record(u64::from(left), u64::from(right), $width, $constant);
        }
    )*};
}

cmp_hook! {
    __sanitizer_cov_trace_cmp1(u8, 1, false);
    __sanitizer_cov_trace_cmp2(u16, 2, false);
    __sanitizer_cov_trace_cmp4(u32, 4, false);
    __sanitizer_cov_trace_cmp8(u64, 8, false);
    __sanitizer_cov_trace_const_cmp1(u8, 1, true);
    __sanitizer_cov_trace_const_cmp2(u16, 2, true);
    __sanitizer_cov_trace_const_cmp4(u32, 4, true);
    __sanitizer_cov_trace_const_cmp8(u64, 8, true);
}

/// A `switch`: `cases` is `[case count, bit width, case values...]`, laid out by LLVM.
// SAFETY: a `no_mangle` symbol cannot clash with another: nothing else in the process defines a
// `__sanitizer_cov_*` name (no libFuzzer, no `libafl_targets`), and the signature is LLVM's.
#[unsafe(no_mangle)]
#[expect(
    unsafe_code,
    reason = "the symbol SanitizerCoverage's instrumented code calls: `no_mangle` is an unsafe attribute"
)]
pub extern "C" fn __sanitizer_cov_trace_switch(value: u64, cases: *const u64) {
    if cases.is_null() {
        return;
    }
    #[expect(unsafe_code, reason = "reads the count LLVM wrote at the table's head")]
    // SAFETY: LLVM passes a table that starts with the number of case values.
    let count = unsafe { cases.read() };
    // A count past what one allocation can hold is not LLVM's: `from_raw_parts` would be
    // undefined behaviour before anything is read.
    let Some(count) = usize::try_from(count).ok().filter(|&n| n <= MAX_CASES) else {
        return;
    };
    #[expect(
        unsafe_code,
        reason = "views the whole table LLVM laid out, once its length is known"
    )]
    // SAFETY: the table holds the count, the bit width and `count` case values, and `count + 2`
    // words fit in `isize::MAX` bytes: the guard above refuses any count past `MAX_CASES`.
    let table = unsafe { std::slice::from_raw_parts(cases, count + 2) };
    record_switch(value, table);
}

/// The log of one switch: each case value against the switched value.
fn record_switch(value: u64, table: &[u64]) {
    let [_, bits, cases @ ..] = table else {
        return;
    };
    let Ok(width) = u8::try_from(bits / 8) else {
        return;
    };
    for &case in cases {
        LOG.record(case, value, width, true);
    }
}

#[cfg(test)]
mod tests {
    /// The hooks write to one log for the process, and so does every loop the engine's tests
    /// run: they all take turns on the engine's lock.
    static SERIAL: &std::sync::Mutex<()> = &crate::engine::ONE_LOOP_AT_A_TIME;

    use super::*;

    #[test]
    fn a_log_keeps_what_it_is_given_in_order() {
        let log = CmpLog::<4>::new();
        log.record(1, 2, 4, false);
        log.record(0x1122, 0x3344, 2, true);
        assert_eq!(log.len(), 2);
        assert_eq!(
            log.entry(0),
            Some(Entry {
                left: 1,
                right: 2,
                width: 4,
                left_is_constant: false
            })
        );
        assert_eq!(
            log.entry(1),
            Some(Entry {
                left: 0x1122,
                right: 0x3344,
                width: 2,
                left_is_constant: true
            })
        );
        assert_eq!(log.entry(2), None);
    }

    #[test]
    fn equal_operands_and_odd_widths_are_dropped() {
        let log = CmpLog::<4>::new();
        log.record(7, 7, 4, false);
        log.record(1, 2, 3, false);
        log.record(1, 2, 0, false);
        assert_eq!(log.len(), 0);
    }

    #[test]
    fn a_full_log_drops_the_rest_and_a_clear_empties_it() {
        let log = CmpLog::<2>::new();
        for n in 0..5 {
            log.record(n, n + 100, 8, false);
        }
        assert_eq!(log.len(), 2);
        assert_eq!(log.entry(1).map(|e| e.left), Some(1));
        assert_eq!(log.entry(2), None);
        log.clear();
        assert_eq!(log.len(), 0);
        log.record(9, 10, 1, false);
        assert_eq!(log.entry(0).map(|e| e.left), Some(9));
    }

    #[test]
    fn a_site_logs_a_few_entries_between_clears() {
        let log = CmpLog::<64>::new();
        // A hot comparison against one constant, with a different value each time.
        for value in 0..50 {
            log.record(0xabcd, value + 1000, 4, true);
        }
        assert_eq!(log.len(), usize::from(DEFAULT_PER_SITE));
        // A switch logs the same cases at every call: each case once is kept, not each call.
        let switch = CmpLog::<64>::new();
        for _ in 0..30 {
            for case in 1..=8 {
                switch.record(case, 99, 1, true);
            }
        }
        assert_eq!(switch.len(), 8 * usize::from(DEFAULT_PER_SITE));
        // The allowance returns after a clear.
        log.clear();
        log.record(0xabcd, 7, 4, true);
        assert_eq!(log.len(), 1);
    }

    #[test]
    fn a_bound_of_zero_is_no_bound() {
        let log = CmpLog::<64>::new();
        log.set_per_site(0);
        for value in 0..50 {
            log.record(0xabcd, value + 1000, 4, true);
        }
        assert_eq!(log.len(), 50);
        assert_eq!(log.attempts(), 50);
    }

    #[test]
    fn a_log_that_is_off_keeps_nothing_and_on_again_keeps_what_follows() {
        let log = CmpLog::<8>::new();
        log.set_enabled(false);
        log.record(1, 2, 4, true);
        log.record(3, 4, 8, false);
        assert_eq!((log.len(), log.attempts()), (0, 0));
        log.set_enabled(true);
        log.record(1, 2, 4, true);
        assert_eq!(log.len(), 1);
    }

    #[test]
    fn an_entry_reads_as_the_mutators_value_of_its_width() {
        let entry = |width, left_is_constant| Entry {
            left: 0x1_0000_0001_0001,
            right: 0x2_0000_0002_0002,
            width,
            left_is_constant,
        };
        assert_eq!(entry(1, false).values(), CmpValues::U8((1, 2, false)));
        assert_eq!(entry(2, true).values(), CmpValues::U16((1, 2, true)));
        assert_eq!(
            entry(4, false).values(),
            CmpValues::U32((0x1_0001, 0x2_0002, false))
        );
        assert_eq!(
            entry(8, true).values(),
            CmpValues::U64((0x1_0000_0001_0001, 0x2_0000_0002_0002, true))
        );
    }

    #[test]
    fn regions_merge_when_they_overlap_touch_or_repeat() {
        let regions = Regions::new();
        regions.add(100, 10);
        regions.add(100, 10); // the same region again, as one module's constructor after another's
        assert_eq!(regions.snapshot(), [(100, 10)]);
        regions.add(105, 10); // overlaps the end
        assert_eq!(regions.snapshot(), [(100, 15)]);
        regions.add(115, 5); // touches the end
        assert_eq!(regions.snapshot(), [(100, 20)]);
        regions.add(10, 5); // apart, and before
        assert_eq!(regions.snapshot(), [(10, 5), (100, 20)]);
        regions.add(0, 1000); // swallows both
        assert_eq!(regions.snapshot(), [(0, 1000)]);
        assert_eq!(regions.counters(), 1000);
    }

    #[test]
    fn regions_stay_in_address_order_wherever_one_is_added() {
        let regions = Regions::new();
        regions.add(200, 10);
        regions.add(100, 10);
        regions.add(400, 10);
        regions.add(300, 10);
        assert_eq!(
            regions.snapshot(),
            [(100, 10), (200, 10), (300, 10), (400, 10)]
        );
        regions.add(250, 10);
        assert_eq!(
            regions.snapshot(),
            [(100, 10), (200, 10), (250, 10), (300, 10), (400, 10)]
        );
        assert_eq!(regions.counters(), 50);
    }

    #[test]
    fn the_largest_switch_is_the_one_whose_table_still_fits_an_allocation() {
        let words = |cases: usize| (cases + 2) as u128 * size_of::<u64>() as u128;
        assert!(words(MAX_CASES) <= isize::MAX as u128);
        assert!(words(MAX_CASES + 1) > isize::MAX as u128);
    }

    #[test]
    fn an_empty_region_is_ignored() {
        let regions = Regions::new();
        regions.add(100, 0);
        assert!(regions.snapshot().is_empty());
    }

    #[test]
    fn a_switch_logs_each_case_against_the_value() {
        // Serialised through the one process-wide log the hooks write to.
        let _guard = SERIAL.lock().unwrap_or_else(PoisonError::into_inner);
        start_log();
        let table: [u64; 5] = [3, 32, 10, 20, 30];
        __sanitizer_cov_trace_switch(20, table.as_ptr());
        // 20 equals the second case: that comparison taught nothing and is dropped.
        assert_eq!(LOG.len(), 2);
        assert_eq!(
            LOG.entry(0)
                .map(|e| (e.left, e.right, e.width, e.left_is_constant)),
            Some((10, 20, 4, true))
        );
        assert_eq!(LOG.entry(1).map(|e| e.left), Some(30));
        // The hooks, and the CmpMap view of what they logged.
        start_log();
        __sanitizer_cov_trace_cmp4(1, 2);
        __sanitizer_cov_trace_const_cmp8(3, 4);
        __sanitizer_cov_trace_cmp1(5, 6);
        __sanitizer_cov_trace_cmp2(7, 8);
        __sanitizer_cov_trace_const_cmp1(9, 10);
        __sanitizer_cov_trace_const_cmp2(11, 12);
        __sanitizer_cov_trace_const_cmp4(13, 14);
        __sanitizer_cov_trace_cmp8(15, 16);
        let mut map = GlobalCmpLog;
        assert_eq!(CmpMap::len(&map), 8);
        assert_eq!(HasLen::len(&map), 8);
        assert_eq!(map.executions_for(0), 1);
        assert_eq!(map.usable_executions_for(0), 1);
        assert_eq!(map.values_of(0, 0), Some(CmpValues::U32((1, 2, false))));
        assert_eq!(map.values_of(1, 0), Some(CmpValues::U64((3, 4, true))));
        assert_eq!(map.values_of(8, 0), None);
        map.reset().expect("reset never fails");
        assert_eq!(CmpMap::len(&map), 0);
    }

    #[test]
    fn a_degenerate_switch_logs_nothing() {
        let _guard = SERIAL.lock().unwrap_or_else(PoisonError::into_inner);
        start_log();
        __sanitizer_cov_trace_switch(1, std::ptr::null());
        record_switch(1, &[]);
        record_switch(1, &[0]);
        record_switch(1, &[1, 1 << 40, 5]);
        // A count no allocation could hold is refused before the slice is built.
        let hostile: [u64; 3] = [u64::MAX, 32, 1];
        __sanitizer_cov_trace_switch(1, hostile.as_ptr());
        let past: [u64; 3] = [MAX_CASES as u64 + 1, 32, 1];
        __sanitizer_cov_trace_switch(1, past.as_ptr());
        assert_eq!(LOG.len(), 0);
    }

    #[test]
    fn counters_init_registers_the_bounds() {
        // Leaked: the process-wide registry keeps the address, and a later `maps()` in the same
        // process (the loop's tests, under `cargo test`) must not read a dead stack frame.
        let counters: &'static mut [u8] = Box::leak(vec![0_u8; 16].into_boxed_slice());
        let range = counters.as_mut_ptr_range();
        __sanitizer_cov_8bit_counters_init(range.start, range.end);
        __sanitizer_cov_8bit_counters_init(range.end, range.start); // reversed: ignored
        let start = range.start as usize;
        assert!(
            regions().snapshot().contains(&(start, 16)),
            "the region is its start and its length: {:?}",
            regions().snapshot()
        );
    }

    /// A comparison as `(left, right, constant)`.
    type Comparison = (u64, u64, bool);

    /// Sites that a weaker mix of the operands would take for one: pairs of comparisons whose
    /// table slot and tag the real mix keeps apart, as `(left, right, constant)` each. Found by
    /// search over the mix with one step weakened at a time.
    const APART: [(Comparison, Comparison); 14] = [
        (
            (12_329_675, 336_046_899, false),
            (1_509_538_681, 1_804_672_919, false),
        ),
        ((1_404_715_894, 0, true), (2_914_751_604, 0, true)),
        (
            (1_580_740_285, 3_657_865_117, false),
            (2_098_512_694, 4_009_084_855, false),
        ),
        ((4_061_328_998, 0, true), (1_862_998_944, 0, true)),
        (
            (3_306_182_432, 3_354_209_160, false),
            (184_220_370, 3_178_329_001, false),
        ),
        ((3_851_160_842, 0, true), (1_872_267_483, 0, true)),
        ((2_070_974_584, 0, true), (2_734_139_680, 0, true)),
        ((1_696_594_879, 0, true), (282_031_300, 0, true)),
        (
            (155_990_008, 850_395_897, false),
            (2_420_166_971, 1_352_489_777, false),
        ),
        (
            (3_148_131_915, 3_595_587_422, false),
            (2_758_006_090, 2_340_788_888, false),
        ),
        ((3_726_763_033, 0, true), (3_724_514_234, 0, true)),
        (
            (4_100_328_278, 3_032_316_056, false),
            (1_954_284_341, 441_310_622, false),
        ),
        // The two operands joined with `|` instead of `^` (the same slot and tag then).
        (
            (564_226_838, 3_801_864_079, false),
            (1_804_516_631, 3_382_605_962, false),
        ),
        // The key folded with its low bits shifted up instead of its high bits down.
        (
            (3_479_269_890, 373_633_234, false),
            (2_329_489_215, 339_677_523, false),
        ),
    ];

    #[test]
    fn two_different_comparisons_are_two_sites() {
        for (one, other) in APART {
            let log = CmpLog::<8>::new();
            log.set_per_site(1);
            log.record(one.0, one.1, 4, one.2);
            log.record(other.0, other.1, 4, other.2);
            assert_eq!(log.len(), 2, "{one:?} and {other:?} share a site");
        }
    }

    #[test]
    fn a_site_is_told_apart_by_its_width_and_by_being_a_constant() {
        let log = CmpLog::<4096>::new();
        log.set_per_site(1);
        let mut wanted = 0;
        for n in 1..=64_u64 {
            for width in [1_u8, 2, 4, 8] {
                for constant in [false, true] {
                    log.record(n * 0x1234_5679, n * 0x0fed_cba7 + 1, width, constant);
                    wanted += 1;
                }
            }
        }
        assert_eq!(log.len(), wanted, "a site was taken for another");
        assert_eq!(log.attempts(), wanted);
    }

    #[test]
    fn a_site_logs_up_to_its_allowance_exactly() {
        for most in [1_u8, 2, 5] {
            let log = CmpLog::<64>::new();
            log.set_per_site(most);
            for n in 0..20 {
                log.record(0x77, 0x1000 + n, 2, true);
            }
            assert_eq!(log.len(), usize::from(most));
            log.clear();
            for n in 0..20 {
                log.record(0x77, 0x1000 + n, 2, true);
            }
            assert_eq!(log.len(), usize::from(most), "the allowance comes back");
        }
    }

    #[test]
    fn the_process_log_takes_the_allowance_it_is_given() {
        let _guard = SERIAL
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        start_log();
        set_per_site(2);
        for _ in 0..6 {
            log_comparison(5, 6);
        }
        assert_eq!(log_len(), 2);
        set_per_site(0);
        start_log();
        for _ in 0..6 {
            log_comparison(5, 6);
        }
        assert_eq!(log_len(), 6);
        set_per_site(DEFAULT_PER_SITE);
        start_log();
    }

    #[test]
    fn the_process_log_can_be_turned_off_and_on() {
        let _guard = SERIAL
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        start_log();
        set_cmplog(false);
        start_log();
        log_comparison(5, 6);
        assert_eq!(log_len(), 0, "a log that is off drops the comparison");
        set_cmplog(true);
        start_log();
        log_comparison(5, 6);
        assert_eq!(log_len(), 1, "a log that is on keeps it");
        stop_log();
        log_comparison(7, 8);
        assert_eq!(
            log_len(),
            1,
            "after its run, it keeps what it has and takes no more"
        );
    }

    #[test]
    fn a_reset_counts_the_log_and_whether_it_overflowed() {
        let _guard = SERIAL
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        set_per_site(0);
        let mut map = GlobalCmpLog;
        let reset = |map: &mut GlobalCmpLog| {
            let before = fill();
            map.reset().expect("reset never fails");
            let after = fill();
            (after.0 - before.0, after.1 - before.1, after.2 - before.2)
        };
        start_log();
        for n in 0..3 {
            log_comparison(n, n + 100);
        }
        assert_eq!(reset(&mut map), (1, 3, 0));
        // Exactly full is not an overflow: an entry past the capacity is.
        let capacity = LOG_CAPACITY as u64;
        for n in 0..capacity {
            log_comparison(n, n + 1_000_000);
        }
        assert_eq!(reset(&mut map), (1, capacity, 0));
        for n in 0..=capacity {
            log_comparison(n, n + 1_000_000);
        }
        assert_eq!(reset(&mut map), (1, capacity, 1));
        assert_eq!(log_len(), 0, "a reset empties the log");
        set_per_site(DEFAULT_PER_SITE);
    }
}
