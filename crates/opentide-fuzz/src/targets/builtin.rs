//! The engine's own check (`cargo xtask fuzz smoke`, ADR 0020): a target whose
//! bug only comparison tracing finds. It lives here, not in the engine, because the
//! engine is never instrumented.

use std::hint::black_box;

use arbitrary::{Result, Unstructured};

use crate::Target;

/// The 32-bit constant [`magic`] compares against first.
pub const MAGIC_32: u32 = 0x4b51_4c21;
/// The 64-bit constant it compares against second.
pub const MAGIC_64: u64 = 0x1122_3344_5566_7788;

/// Panics when the input starts with [`MAGIC_32`] and then [`MAGIC_64`], both
/// little-endian. Two random draws that long would take 2^96 inputs; comparison
/// tracing reads each constant off the comparison and writes it into the input.
pub fn magic(u: &mut Unstructured<'_>) -> Result<()> {
    let first: u32 = black_box(u.arbitrary()?);
    if first == MAGIC_32 {
        let second: u64 = black_box(u.arbitrary()?);
        assert!(second != MAGIC_64, "magic found");
    }
    Ok(())
}

/// The built-in targets.
pub const TARGETS: &[Target] = &[Target {
    name: "magic",
    format: 1,
    run: magic,
}];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn magic_passes_everything_but_the_two_constants() {
        assert!(
            magic(&mut Unstructured::new(&[])).is_ok(),
            "an exhausted input draws zeros"
        );
        assert!(magic(&mut Unstructured::new(&[0; 12])).is_ok());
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
}
