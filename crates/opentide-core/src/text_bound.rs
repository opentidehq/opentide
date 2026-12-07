//! The 4 GiB text bound, decided once (#2713, #843).
//!
//! A text a lexer, a parser or a position kernel reads must be shorter than
//! `u32::MAX` bytes (`opentide_spec::text_within_bound`): then every byte
//! offset into it, every rowan `TextSize` and every LSP `u32` line, column
//! or offset computed from it is exact. A longer text would get clamped
//! offsets, so wrong spans without an error. Every edge text enters by
//! (the language server's `didOpen` and `didChange`, the command line's and
//! the workspace's file reads, the MCP tools, the Python and WebAssembly
//! `highlight`) asks [`check_len`] or [`check_text`] and refuses a text at
//! or past the bound with [`TextTooLarge`], its usual error, never truncating.
//!
//! Proved with Verus (`cargo xtask verify`): [`fits`] is exactly
//! `opentide_spec::text_within_bound(len)`, for every length. [`check_len`]
//! and [`check_text`] are outside `verus!`: each is `fits` and an `Ok` or an
//! error, which the tests hold, so a caller that holds the `Ok` meets the
//! proved callers' precondition.

use std::fmt;

use vstd::prelude::*;

verus! {

/// The first length no text may have: `u32::MAX` bytes (4 GiB less one).
pub const TEXT_LIMIT: u64 = u32::MAX as u64;

/// Whether a text of `len` bytes is within the bound.
///
/// Proved: exactly `opentide_spec::text_within_bound(len)`, for every
/// length, so the answer is the proved callers' precondition.
#[must_use]
pub fn fits(len: u64) -> (r: bool)
    ensures
        r == opentide_spec::text_within_bound(len as nat),
{
    len < TEXT_LIMIT
}

} // verus!

/// A text at or past the bound ([`TEXT_LIMIT`]): refused, never truncated.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TextTooLarge {
    /// The bytes the text holds.
    pub len: u64,
}

impl fmt::Display for TextTooLarge {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "the text is too large: {} bytes, and the limit is 4 GiB less one byte \
             ({TEXT_LIMIT} bytes)",
            self.len
        )
    }
}

impl std::error::Error for TextTooLarge {}

/// `Ok` for a text of `len` bytes within the bound, [`TextTooLarge`] for one
/// at or past it. Takes the length, so a caller that cannot hold such a text
/// (a file's metadata, a test) decides before reading it.
///
/// # Errors
///
/// `len` is `u32::MAX` or more.
pub fn check_len(len: u64) -> Result<(), TextTooLarge> {
    if fits(len) {
        Ok(())
    } else {
        Err(TextTooLarge { len })
    }
}

/// [`check_len`] of `text`'s bytes.
///
/// # Errors
///
/// The text is `u32::MAX` bytes or more.
pub fn check_text(text: &str) -> Result<(), TextTooLarge> {
    check_len(text.len() as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_pointer_width = "64")]
    #[test]
    fn a_text_of_u32_max_bytes_is_too_large() {
        // Zeroed pages are mapped lazily, and NUL is valid UTF-8: no memory is committed.
        let len = u32::MAX as usize;
        let text = String::from_utf8(vec![0u8; len]).expect("NUL bytes are UTF-8");
        assert_eq!(
            check_text(&text),
            Err(TextTooLarge {
                len: u64::from(u32::MAX)
            })
        );
        assert!(check_text("a text").is_ok());
    }

    #[test]
    fn the_bound_is_one_below_u32_max() {
        assert!(check_len(0).is_ok());
        assert!(check_len(u64::from(u32::MAX) - 1).is_ok());
        assert_eq!(
            check_len(u64::from(u32::MAX)),
            Err(TextTooLarge {
                len: u64::from(u32::MAX)
            })
        );
        assert!(check_len(u64::from(u32::MAX) + 1).is_err());
        assert!(check_len(u64::MAX).is_err());
    }

    #[test]
    fn every_offset_of_an_accepted_text_is_an_exact_text_size() {
        let last = u32::try_from(TEXT_LIMIT - 1).unwrap();
        assert!(last < u32::MAX);
        assert_eq!(u32::try_from(TEXT_LIMIT).unwrap(), u32::MAX);
    }

    #[test]
    fn the_message_names_the_size_and_the_limit() {
        let message = check_len(5_000_000_000).unwrap_err().to_string();
        assert!(message.contains("5000000000 bytes"), "{message}");
        assert!(message.contains("4294967295"), "{message}");
    }

    #[test]
    fn a_text_in_memory_is_checked_by_its_byte_length() {
        assert!(check_text("héllo").is_ok());
    }
}
