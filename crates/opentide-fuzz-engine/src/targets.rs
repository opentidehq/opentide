//! The targets the engine can run, by name.
//!
//! `magic` is the engine's own check (`cargo xtask fuzz smoke`): two constants behind
//! `arbitrary` draws, which only CmpLog's input-to-state replacement solves in seconds.

use crate::engine::RunFn;
use arbitrary::{Result, Unstructured};
use std::hint::black_box;

/// The 32-bit constant `magic` compares against first.
pub const MAGIC_32: u32 = 0x4b51_4c21;
/// The 64-bit constant it compares against second.
pub const MAGIC_64: u64 = 0x1122_3344_5566_7788;

/// Panics when the input starts with [`MAGIC_32`] and then [`MAGIC_64`].
///
/// # Errors
/// When the input is too short to draw from.
pub fn magic(input: &mut Unstructured<'_>) -> Result<()> {
    let first: u32 = black_box(input.arbitrary()?);
    if first == MAGIC_32 {
        let second: u64 = black_box(input.arbitrary()?);
        assert!(second != MAGIC_64, "magic found");
    }
    Ok(())
}

/// Every target's name and function.
#[must_use]
pub fn all() -> Vec<(&'static str, RunFn)> {
    vec![("magic", magic)]
}

/// The target called `name`.
#[must_use]
pub fn find(name: &str) -> Option<RunFn> {
    all()
        .into_iter()
        .find(|(known, _)| *known == name)
        .map(|(_, run)| run)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn magic_passes_everything_but_the_two_constants() {
        assert!(
            magic(&mut Unstructured::new(&[])).is_ok(),
            "an exhausted input draws zeros"
        );
        assert!(magic(&mut Unstructured::new(&[0; 4])).is_ok());
        let mut near = MAGIC_32.to_le_bytes().to_vec();
        near.extend_from_slice(&[0; 8]);
        assert!(magic(&mut Unstructured::new(&near)).is_ok());
    }

    #[test]
    #[should_panic(expected = "magic found")]
    fn magic_panics_on_the_two_constants() {
        let mut bytes = MAGIC_32.to_le_bytes().to_vec();
        bytes.extend_from_slice(&MAGIC_64.to_le_bytes());
        let _ = magic(&mut Unstructured::new(&bytes));
    }

    #[test]
    fn targets_are_found_by_name() {
        assert!(find("magic").is_some());
        assert!(find("nope").is_none());
        assert_eq!(all().len(), 1);
    }
}
