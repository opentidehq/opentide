//! The repairs the proved builders make (#2617, #2652): a position a
//! decoder gave out of order or past its scalar, an escape that would
//! overlap the one before it, a map pushed with a length other than its
//! text's, a slice of a map that would have been out of bounds. Each is
//! kept from breaking a proved invariant, and counted here: zero in a
//! correct decoder, as `opentide_parse::repairs` is in a correct grammar.
//! The decoder tests, the corpus and the fuzz targets compare it before and
//! after their work, so a decoder that starts to rely on a repair fails
//! them instead of being quietly mended.

use std::sync::atomic::{AtomicUsize, Ordering};

use vstd::prelude::*;

/// How many repairs this process has made.
static REPAIRS: AtomicUsize = AtomicUsize::new(0);

#[cfg(test)]
std::thread_local! {
    /// This thread's repairs, for this crate's tests: `cargo test` runs them
    /// as threads of one process, and some tests make repairs on purpose.
    static THREAD_REPAIRS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

verus! {

/// Counts one repair. It claims nothing (no `ensures`): the proofs do not
/// rest on it. Trusted: docs/internal/proofs.md.
#[verifier::external_body]
pub(crate) fn note_repair() {
    REPAIRS.fetch_add(1, Ordering::Relaxed);
    #[cfg(test)]
    THREAD_REPAIRS.with(|count| count.set(count.get() + 1));
}

} // verus!

/// How many repairs the scalar and assembled-injection builders have made
/// in this process (see the module doc): zero in a correct engine.
#[must_use]
pub fn repairs() -> usize {
    REPAIRS.load(Ordering::Relaxed)
}

/// The repairs made on this thread (tests only): exact where [`repairs`],
/// shared by every test thread, is not.
#[cfg(test)]
pub(crate) fn thread_repairs() -> usize {
    THREAD_REPAIRS.with(std::cell::Cell::get)
}

#[cfg(test)]
mod tests {
    use super::{note_repair, repairs, thread_repairs};

    /// A repair is counted, in the process's total and in the thread's: the total only grows
    /// (other tests make repairs at the same time), the thread's is exact.
    #[test]
    fn a_repair_is_counted() {
        let (total, mine) = (repairs(), thread_repairs());
        note_repair();
        assert_eq!(thread_repairs(), mine + 1);
        assert!(repairs() > total);
        note_repair();
        assert_eq!(thread_repairs(), mine + 2);
        assert!(repairs() >= total + 2);
    }
}
