//! One MCP message per line, proved with Verus (#2631,
//! `.agents/skills/verus/SKILL.md`): how the line reader of
//! `interactive::serve_lines` frames what the client sent.
//!
//! The client's stdin is read a line at a time with `BufRead::read_until`,
//! which std documents to return the bytes through the first newline, or to the
//! end of input: a line holds no newline but its last byte. [`terminate`] is
//! the one thing the reader adds, and it is proved: a message the client sent
//! without a final newline is framed now (the transport adds one only once the
//! pipe ends, after the message's answer, which it would never write), and
//! nothing else changes, so for every line `read_until` returns the pipe gets
//! exactly one newline-terminated message: a message is never split (no
//! newline inside it) and two are never merged (the newline ends it).
//!
//! Trusted (`docs/internal/proofs.md`): `read_until`'s documented behaviour,
//! the hypothesis of `terminate`'s contract. A normal build erases the specs and
//! proofs.

use vstd::prelude::*;

/// `line` ends in a newline: the one it came with, or one added.
///
/// Given what `read_until` returns (no newline before the last byte), the
/// result is one framed message; nothing but a final newline is ever added.
#[verus_spec(
    ensures
        (forall|k: int| 0 <= k < old(line)@.len() - 1 ==> #[trigger] old(line)@[k] != 10u8)
            ==> is_one_line(final(line)@),
        final(line)@ == old(line)@ || final(line)@ == old(line)@.push(10u8),
)]
pub fn terminate(line: &mut Vec<u8>) {
    let n = line.len();
    if n == 0 || line[n - 1] != 10 {
        line.push(10);
        proof! {
            if forall|k: int| 0 <= k < old(line)@.len() - 1 ==> #[trigger] old(line)@[k] != 10u8 {
                assert forall|k: int| 0 <= k < line@.len() - 1 implies line@[k] != 10u8 by {
                    assert(line@[k] == old(line)@[k]);
                    if k == n as int - 1 {
                        assert(old(line)@[n as int - 1] != 10u8);
                    }
                }
            }
        };
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// `bytes` is one framed message: it ends in a newline, and holds no other.
pub open spec fn is_one_line(bytes: Seq<u8>) -> bool {
    &&& bytes.len() > 0
    &&& bytes.last() == 10u8
    &&& forall|k: int| 0 <= k < bytes.len() - 1 ==> #[trigger] bytes[k] != 10u8
}

} // verus!

#[cfg(test)]
mod tests {
    use super::terminate;

    #[test]
    fn a_line_without_its_newline_gets_one_and_a_line_with_one_keeps_it() {
        let mut line = b"{\"jsonrpc\":\"2.0\"}".to_vec();
        terminate(&mut line);
        assert_eq!(line, b"{\"jsonrpc\":\"2.0\"}\n");
        terminate(&mut line);
        assert_eq!(line, b"{\"jsonrpc\":\"2.0\"}\n");
        let mut one = b"x".to_vec();
        terminate(&mut one);
        assert_eq!(one, b"x\n");
    }
}
