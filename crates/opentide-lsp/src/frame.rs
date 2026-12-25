//! Message framing, proved with Verus (#2631, `.agents/skills/verus/SKILL.md`):
//! the bytes of one `Content-Length` frame, read from a stream.
//!
//! `read_raw` is the kernel under `protocol::read_raw_frame`: it reads a
//! frame's header lines, then its body, and returns the frame's bytes as
//! `lsp-server`'s `Message::read` reads them. Proved for every input stream
//! (the stream is the ghost sequence of its unread bytes, `Input::view`):
//!
//! - **What is read is the frame, and not a byte more.** On `Ok`, the bytes
//!   returned are exactly the prefix `scan` names, the stream is left at
//!   the first byte after it (the next frame's), and a body is read in
//!   requests of at most the bytes it still lacks.
//! - **What it asks memory for is bounded by what arrived.** The code asks
//!   for one up-front reservation, `body_reserve`, `min(Content-Length,
//!   RESERVE)`, and otherwise only for the bytes it reads (each read asks for
//!   room for at most `CHUNK` bytes, and keeps what arrived): a header naming
//!   4 GiB reserves 1 MiB and then fails with `UnexpectedEof` when the body is
//!   not there (#843). The capacity `Vec` then has is std's amortised growth,
//!   which the proof does not model.
//! - **A broken header ends the session, without a panic.** Every header
//!   line is classified by `header_line`, a total function of its bytes.
//! - **Writing and reading agree.** `lemma_frames_round_trip`: frames
//!   written back to back (`frame_of`, what `lsp-server` writes) read back
//!   as the same bodies, in order; `read_bodies`, the reader of
//!   `protocol::frame_bodies`, gives back exactly those bodies
//!   (`lemma_bodies_round_trip`), each the bytes after the header `read_raw`
//!   names (`Scan::Frame`'s `start`).
//!
//! The stream's reads are the trusted edge (`Input`, `docs/internal/proofs.md`):
//! `BufRead::read_until` and `Read::read` are specified by what std documents
//! them to do, and nothing more; `scan` is how lsp-server 0.10.0 frames
//! (`read_msg_text`), which a differential test holds against `Message::read`. A normal build erases the specs
//! and proofs.

use std::io::{self, BufRead};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::utf8::valid_utf8;

/// A byte stream: the reader of `protocol::read_raw_frame`, seen through the
/// unread bytes it holds, `Input::view`. The trusted edge of this module
/// (`docs/internal/proofs.md`): each method is specified by what the
/// `BufRead` methods it calls document, and nothing more.
pub struct Input<'a> {
    reader: &'a mut dyn BufRead,
}

impl<'a> Input<'a> {
    /// A stream over `reader`.
    pub fn new(reader: &'a mut dyn BufRead) -> Self {
        Self { reader }
    }
}

/// The most a header makes the reader reserve up front for a body: 1 MiB.
#[verus_verify]
pub const RESERVE: usize = 1_048_576;

/// What a header line is to the reader.
#[verus_verify]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Header {
    /// The blank line that ends the header.
    End,
    /// `Content-Length: n`.
    Length(usize),
    /// Any other `Name: value`.
    Other,
    /// A line `lsp-server` refuses: the session ends, nothing after it can
    /// be framed.
    Broken,
}

/// Where reading a frame from `input` ends.
#[verus_verify]
#[cfg(verus_keep_ghost)]
pub enum Scan {
    /// A whole frame: its header and `Content-Length` body, ending at `end`.
    Frame { start: nat, end: nat },
    /// A header `lsp-server` refuses, or the end of input in the header:
    /// what was read so far, `input[..end]`, is returned.
    Stopped { end: nat },
    /// A body the input ends before: the session ends with `UnexpectedEof`.
    ShortBody,
}

// ---------------------------------------------------------------------------
// The kernel.

/// Whether `s[..hi]` is `": "`-free before `i`, found at the first match.
#[verus_spec(r =>
    requires
        hi <= s.len(),
    ensures
        match colon_space(s@.take(hi as int)) {
            Some(i) => r == Some(i as usize) && i + 2 <= hi,
            None => r is None,
        },
)]
fn find_colon_space(s: &[u8], hi: usize) -> Option<usize> {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hi <= s.len(),
            i <= hi,
            colon_space(s@.take(hi as int)) == colon_space_from(s@.take(hi as int), i as nat),
        decreases hi - i,
    ))]
    while hi > 0 && i < hi - 1 {
        if s[i] == 58 && s[i + 1] == 32 {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The byte `i` of `content-length`.
#[verus_spec(b => requires i < 14, ensures b == content_length_name()[i as int])]
fn content_length_byte(i: usize) -> u8 {
    match i {
        0 => 99,
        1 => 111,
        2 => 110,
        3 => 116,
        4 => 101,
        5 => 110,
        6 => 116,
        7 => 45,
        8 => 108,
        9 => 101,
        10 => 110,
        11 => 103,
        12 => 116,
        _ => 104,
    }
}

/// `s[..hi]` is `Content-Length` in any letter case.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reasons about comparisons, not `RangeInclusive::contains`"
)]
#[verus_spec(r => requires hi <= s.len(), ensures r == is_content_length(s@.take(hi as int)))]
fn is_content_length_prefix(s: &[u8], hi: usize) -> bool {
    if hi != 14 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hi == 14,
            hi <= s.len(),
            i <= 14,
            forall|j: int| 0 <= j < i ==> lower(#[trigger] s@[j]) == content_length_name()[j],
        decreases 14 - i,
    ))]
    while i < 14 {
        let b = s[i];
        let lowered = if b >= 65 && b <= 90 { b + 32 } else { b };
        if lowered != content_length_byte(i) {
            proof! {
                assert(!is_content_length(s@.take(hi as int))) by {
                    assert(s@.take(hi as int)[i as int] == s@[i as int]);
                }
            }
            return false;
        }
        i += 1;
    }
    proof! {
        assert(is_content_length(s@.take(hi as int))) by {
            assert forall|j: int| 0 <= j < 14 implies lower(#[trigger] s@.take(hi as int)[j])
                == content_length_name()[j] by {
                assert(s@.take(hi as int)[j] == s@[j]);
            }
        }
    }
    true
}

/// `s[lo..hi].parse::<usize>()`.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reasons about comparisons, not `RangeInclusive::contains`"
)]
#[verus_spec(r =>
    requires
        lo <= hi <= s.len(),
    ensures
        r == parse_usize(s@.subrange(lo as int, hi as int)),
)]
fn parse_usize_range(s: &[u8], lo: usize, hi: usize) -> Option<usize> {
    proof_decl! { let ghost value = s@.subrange(lo as int, hi as int); }
    let mut start = lo;
    if lo < hi && s[lo] == 43 {
        start = lo + 1;
    }
    proof! {
        assert(value.len() == hi - lo);
        assert(lo < hi ==> value[0] == s@[lo as int]);
    }
    proof_decl! { let ghost digits = unsigned(value); }
    proof! { assert(digits =~= s@.subrange(start as int, hi as int)); }
    if start == hi {
        return None;
    }
    let mut acc: usize = 0;
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= i <= hi,
            hi <= s.len(),
            lo <= start,
            value == s@.subrange(lo as int, hi as int),
            digits == unsigned(value),
            digits =~= s@.subrange(start as int, hi as int),
            all_digits(s@.subrange(start as int, i as int)),
            acc as nat == digits_val(s@.subrange(start as int, i as int)),
        decreases hi - i,
    ))]
    while i < hi {
        let b = s[i];
        if b < 48 || b > 57 {
            proof! {
                assert(!is_digit(s@[i as int]));
                assert(digits[i as int - start as int] == s@[i as int]);
                assert(!all_digits(digits));
                lemma_parse_usize_none(value, digits);
            }
            return None;
        }
        let d = (b - 48) as usize;
        if acc > (usize::MAX - d) / 10 {
            // `acc * 10 + d` exceeds `usize::MAX`: every longer run of digits
            // does too, since a digit never lowers the value.
            proof! {
                if all_digits(digits) {
                    let run = s@.subrange(start as int, i as int + 1);
                    assert(run.drop_last() =~= s@.subrange(start as int, i as int));
                    assert(run.last() == s@[i as int]);
                    assert(digits_val(run) == acc as nat * 10 + d as nat);
                    assert(acc as nat * 10 + d as nat > usize::MAX as nat) by (nonlinear_arith)
                        requires
                            acc > (usize::MAX - d) / 10,
                            d <= 9,
                    ;
                    assert(digits.take((i + 1 - start) as int) =~= run);
                    lemma_digits_val_monotonic(digits, (i + 1 - start) as nat);
                    assert(digits_val(digits) > usize::MAX as nat);
                }
                lemma_parse_usize_none(value, digits);
            }
            return None;
        }
        proof! {
            assert(s@.subrange(start as int, i as int + 1).drop_last()
                =~= s@.subrange(start as int, i as int));
            assert(s@.subrange(start as int, i as int + 1).last() == s@[i as int]);
            assert forall|j: int| 0 <= j < s@.subrange(start as int, i as int + 1).len() implies is_digit(
                #[trigger] s@.subrange(start as int, i as int + 1)[j],
            ) by {
                if j < i - start {
                    assert(s@.subrange(start as int, i as int)[j] == s@.subrange(
                        start as int,
                        i as int + 1,
                    )[j]);
                }
            }
            assert(acc * 10 + d <= usize::MAX) by (nonlinear_arith)
                requires
                    acc <= (usize::MAX - d) / 10,
                    d <= 9,
            ;
        }
        acc = acc * 10 + d;
        i += 1;
    }
    proof! { assert(s@.subrange(start as int, hi as int) =~= digits); }
    Some(acc)
}

#[verus_verify]
impl Input<'_> {
    /// Appends the next line to `buf`: `BufRead::read_until(b'\n', buf)`,
    /// which takes bytes through the first newline or to the end of input.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r is Ok ==> ({
                let n = r->Ok_0 as nat;
                &&& n == line_len(old(self)@)
                &&& final(buf)@ == old(buf)@ + old(self)@.take(n as int)
                &&& final(self)@ == old(self)@.skip(n as int)
            }),
    )]
    pub fn read_line(&mut self, buf: &mut Vec<u8>) -> io::Result<usize> {
        self.reader.read_until(b'\n', buf)
    }

    /// Appends at most `max` of the next bytes to `buf`, and consumes exactly
    /// those: one `Read::read` straight into `buf`'s spare room (at most
    /// [`CHUNK`] bytes at a time), which `BufRead` consumes as it returns
    /// them. Zero only at the end of input.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            r is Ok ==> ({
                let n = r->Ok_0 as nat;
                &&& n <= max
                &&& n <= old(self)@.len()
                &&& final(buf)@ == old(buf)@ + old(self)@.take(n as int)
                &&& final(self)@ == old(self)@.skip(n as int)
                &&& (max > 0 && n == 0) ==> old(self)@.len() == 0
            }),
    )]
    pub fn read_chunk(&mut self, buf: &mut Vec<u8>, max: usize) -> io::Result<usize> {
        let start = buf.len();
        buf.resize(start + max.min(CHUNK), 0);
        loop {
            match self.reader.read(&mut buf[start..]) {
                Ok(n) => {
                    buf.truncate(start + n);
                    return Ok(n);
                }
                Err(err) if err.kind() == io::ErrorKind::Interrupted => {}
                Err(err) => {
                    buf.truncate(start);
                    return Err(err);
                }
            }
        }
    }
}

/// The most one read of a body asks for: 64 KiB.
#[verus_verify]
pub const CHUNK: usize = 65_536;

/// The error a body the stream ends before gives: what `read_exact`
/// reports, which `lsp-server` returned here.
#[verus_verify(external_body)]
fn short_body() -> io::Error {
    io::Error::new(io::ErrorKind::UnexpectedEof, "failed to fill whole buffer")
}

/// What a header line is to the reader: `line` as `read_until` returned it.
#[verus_spec(h => ensures h == line_kind(line@, valid_utf8(line@)))]
pub fn header_line(line: &[u8]) -> Header {
    let utf8 = std::str::from_utf8(line).is_ok();
    let n = line.len();
    if !utf8 || n < 2 || line[n - 2] != 13 || line[n - 1] != 10 {
        return Header::Broken;
    }
    // `content` is `line[..n - 2]`.
    let content = n - 2;
    if content == 0 {
        return Header::End;
    }
    let Some(colon) = find_colon_space(line, content) else {
        return Header::Broken;
    };
    if !is_content_length_prefix(line, colon) {
        proof! {
            assert(!is_content_length(line@.take(content as int).take(colon as int))) by {
                assert(line@.take(content as int).take(colon as int) =~= line@.take(colon as int));
            }
        }
        return Header::Other;
    }
    proof! { assert(line@.take(content as int).take(colon as int) =~= line@.take(colon as int)); }
    proof! {
        assert(line@.take(content as int).skip(colon as int + 2) =~= line@.subrange(
            colon as int + 2,
            content as int,
        ));
    }
    match parse_usize_range(line, colon + 2, content) {
        Some(length) => Header::Length(length),
        None => Header::Broken,
    }
}

/// The bytes a `Content-Length` of `size` reserves up front: the length,
/// but never more than `RESERVE`.
#[verus_spec(r => ensures r <= RESERVE, r <= size, r == size || r == RESERVE)]
pub fn body_reserve(size: usize) -> usize {
    if size < RESERVE { size } else { RESERVE }
}

/// Reads the next frame's bytes from `input`, header and body, for
/// `lsp-server` to parse from memory (`protocol::read_raw_frame`).
///
/// On `Ok`, the bytes are exactly the prefix `scan` names, with where the
/// body starts for a whole frame, and `input` is left at the byte after it.
/// A body `input` ends before is an `Err`. Memory is asked for once up front,
/// `body_reserve` bytes once the header is read, and otherwise for the bytes
/// read (room for at most `CHUNK` a read, kept to what arrived).
#[expect(
    clippy::too_many_lines,
    clippy::question_mark,
    reason = "one loop and its proof; Verus does not support `?`"
)]
#[verus_spec(r =>
    ensures
        r is Ok ==> match scan(old(input)@) {
            Scan::Frame { start, end } => {
                &&& 0 < start <= end <= old(input)@.len()
                &&& r->Ok_0.0@ == old(input)@.take(end as int)
                &&& r->Ok_0.1 matches Some(at) && at as nat == start
                &&& final(input)@ == old(input)@.skip(end as int)
            },
            Scan::Stopped { end } => {
                &&& r->Ok_0.0@ == old(input)@.take(end as int)
                &&& r->Ok_0.1 is None
                &&& final(input)@ == old(input)@.skip(end as int)
            },
            Scan::ShortBody => false,
        },
        scan(old(input)@) is ShortBody ==> r is Err,
)]
pub fn read_raw(input: &mut Input) -> io::Result<(Vec<u8>, Option<usize>)> {
    proof_decl! { let ghost whole = input@; }
    let mut raw: Vec<u8> = Vec::new();
    let mut size: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            whole == old(input)@,
            raw@ == whole.take(raw@.len() as int),
            raw@.len() <= whole.len(),
            input@ == whole.skip(raw@.len() as int),
            scan(whole) == scan_from(whole, raw@.len() as nat, size),
        decreases whole.len() - raw@.len(),
    ))]
    loop {
        let mut line: Vec<u8> = Vec::new();
        proof_decl! { let ghost before = input@; }
        let n = match input.read_line(&mut line) {
            Ok(n) => n,
            Err(err) => return Err(err),
        };
        proof! {
            lemma_line_len(before);
        }
        proof_decl! { let ghost at: nat = raw@.len(); }
        if n == 0 {
            proof! {
                assert(before.len() == 0);
                assert(whole.skip(at as int).len() == 0);
                assert(at == whole.len());
                assert(scan_from(whole, at as nat, size) == Scan::Stopped { end: at as nat });
                assert(scan(whole) == Scan::Stopped { end: at as nat });
                assert(whole.take(at as int) =~= whole);
                assert(whole.skip(at as int) =~= input@);
            }
            return Ok((raw, None));
        }
        raw.extend_from_slice(&line);
        let kind = header_line(&line);
        proof! {
            assert(line@ == before.take(n as int));
            assert(before == whole.skip(at as int));
            assert(raw@ == whole.take((at + n) as int)) by {
                assert(whole.take(at as int) + whole.skip(at as int).take(n as int) =~= whole.take(
                    (at + n) as int,
                ));
            }
            assert(input@ == whole.skip((at + n) as int)) by {
                assert(whole.skip(at as int).skip(n as int) =~= whole.skip((at + n) as int));
            }
            assert(kind == line_kind(line@, valid_utf8(line@)));
            assert(n as nat == line_len(whole.skip(at as int)));
            assert(kind == line_kind(
                whole.skip(at as int).take(line_len(whole.skip(at as int)) as int),
                valid_utf8(whole.skip(at as int).take(line_len(whole.skip(at as int)) as int)),
            ));
            lemma_scan_step(whole, at as nat, size, kind);
        }
        match kind {
            Header::Broken => {
                proof! {
                    assert(scan(whole) == Scan::Stopped { end: (at + n) as nat });
                }
                return Ok((raw, None));
            }
            Header::Other => {}
            Header::Length(length) => {
                size = Some(length);
            }
            Header::End => {
                let Some(length) = size else {
                    proof! {
                        assert(scan(whole) == Scan::Stopped { end: (at + n) as nat });
                    }
                    return Ok((raw, None));
                };
                let start = raw.len();
                let reserve = body_reserve(length);
                raw.reserve(reserve);
                let mut got: usize = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        whole == old(input)@,
                        got <= length,
                        raw@.len() <= whole.len(),
                        raw@.len() == at + n + got,
                        start == at + n,
                        raw@ == whole.take(raw@.len() as int),
                        input@ == whole.skip(raw@.len() as int),
                        size == Some(length),
                        scan(whole) == if whole.len() - (at + n) >= length {
                            Scan::Frame { start: (at + n) as nat, end: (at + n + length) as nat }
                        } else {
                            Scan::ShortBody
                        },
                    decreases length - got,
                ))]
                while got < length {
                    proof_decl! { let ghost before = input@; }
                    let chunk = match input.read_chunk(&mut raw, length - got) {
                        Ok(chunk) => chunk,
                        Err(err) => return Err(err),
                    };
                    if chunk == 0 {
                        proof! {
                            assert(before.len() == 0);
                            assert(whole.len() == at + n + got);
                        }
                        return Err(short_body());
                    }
                    proof! {
                        assert(before == whole.skip((at + n + got) as int));
                        assert(raw@ == whole.take((at + n + got + chunk) as int)) by {
                            assert(whole.take((at + n + got) as int) + whole.skip((at + n + got) as int).take(
                                chunk as int,
                            ) =~= whole.take((at + n + got + chunk) as int));
                        }
                        assert(input@ == whole.skip((at + n + got + chunk) as int)) by {
                            assert(whole.skip((at + n + got) as int).skip(chunk as int)
                                =~= whole.skip((at + n + got + chunk) as int));
                        }
                    }
                    got += chunk;
                }
                proof! {
                    assert(whole.len() - (at + n) >= length);
                }
                return Ok((raw, Some(start)));
            }
        }
    }
}

/// The bodies of the frames `input` holds, one after the other, until one
/// is not a whole frame; and whether the stream ended them without an error.
/// Without one, they are all the frames (`all_frames`): `frames_of(bodies)`
/// gives `bodies` back (`lemma_bodies_round_trip`).
#[expect(clippy::manual_let_else, reason = "the error arm carries its proof")]
#[verus_spec(r =>
    ensures
        read_frames(old(input)@, r.0@.len()) == views(r.0@),
        r.1 ==> all_frames(old(input)@, views(r.0@)),
)]
pub fn read_bodies(input: &mut Input) -> (Vec<Vec<u8>>, bool) {
    proof_decl! { let ghost whole = input@; }
    let mut bodies: Vec<Vec<u8>> = Vec::new();
    proof_decl! { let ghost mut at: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            whole == old(input)@,
            0 <= at <= whole.len(),
            input@ == whole.skip(at),
            forall|m: nat|
                #[trigger] read_frames(whole, bodies@.len() + m) == views(bodies@) + read_frames(
                    whole.skip(at),
                    m,
                ),
        decreases whole.len() - at,
    ))]
    loop {
        proof_decl! { let ghost before = input@; }
        let (mut raw, start) = match read_raw(input) {
            Ok(read) => read,
            Err(_) => {
                proof! {
                    assert(read_frames(whole.skip(at), 0) == Seq::<Seq<u8>>::empty());
                    assert(read_frames(whole, bodies@.len() + 0) =~= views(bodies@));
                }
                return (bodies, false);
            }
        };
        let Some(start) = start else {
            proof! {
                assert(read_frames(whole.skip(at), 0) == Seq::<Seq<u8>>::empty());
                assert(read_frames(whole.skip(at), 1) == Seq::<Seq<u8>>::empty());
                assert(read_frames(whole, bodies@.len() + 0) =~= views(bodies@));
                assert(read_frames(whole, bodies@.len() + 1) =~= views(bodies@));
            }
            return (bodies, true);
        };
        proof_decl! { let ghost end: int = raw@.len() as int; }
        let body = raw.split_off(start);
        proof! {
            let (s, e) = match scan(before) {
                Scan::Frame { start, end } => (start, end),
                _ => (0nat, 0nat),
            };
            assert(scan(before) == Scan::Frame { start: s, end: e });
            assert(start == s && end == e);
            assert(before.take(e as int).subrange(s as int, e as int) =~= before.subrange(
                s as int,
                e as int,
            ));
            assert(body@ =~= before.subrange(s as int, e as int));
            assert(before.skip(end) =~= whole.skip(at + end));
            assert forall|m: nat| #[trigger] read_frames(whole, bodies@.len() + 1 + m)
                == views(bodies@.push(body)) + read_frames(whole.skip(at + end), m) by {
                assert(read_frames(before, m + 1) == seq![body@] + read_frames(
                    before.skip(end),
                    m,
                ));
                assert(read_frames(whole, bodies@.len() + (m + 1)) == views(bodies@)
                    + read_frames(before, m + 1));
                assert(views(bodies@.push(body)) =~= views(bodies@).push(body@));
                assert(bodies@.len() + 1 + m == bodies@.len() + (m + 1));
            }
        }
        bodies.push(body);
        proof! {
            at = at + end;
        };
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

// `std::io::Error`, opaque: the kernel only passes it on.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExIoError(io::Error);

// ---------------------------------------------------------------------------
// The specification: what the bytes of a frame are.
/// The bytes `read_until(b'\n')` takes from `s`: through its first newline,
/// else all of it.
pub open spec fn line_len(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s[0] == 10u8 {
        1
    } else {
        1 + line_len(s.skip(1))
    }
}

/// A line is at most what there is; it ends at a newline or at the end of `s`,
/// and holds no other newline.
pub proof fn lemma_line_len(s: Seq<u8>)
    ensures
        line_len(s) <= s.len(),
        s.len() > 0 ==> line_len(s) > 0,
        line_len(s) > 0 && line_len(s) < s.len() ==> s[line_len(s) - 1] == 10u8,
        line_len(s) > 0 && s[line_len(s) - 1] != 10u8 ==> line_len(s) == s.len(),
        forall|k: int| 0 <= k < line_len(s) - 1 ==> s[k] != 10u8,
    decreases s.len(),
{
    if s.len() > 0 && s[0] != 10u8 {
        lemma_line_len(s.skip(1));
        assert forall|k: int| 0 <= k < line_len(s) - 1 implies s[k] != 10u8 by {
            if k > 0 {
                assert(s.skip(1)[k - 1] == s[k]);
            }
        }
        if line_len(s) > 0 && line_len(s) < s.len() {
            assert(s.skip(1)[line_len(s) - 2] == s[line_len(s) - 1]);
        }
        if line_len(s) > 0 && s[line_len(s) - 1] != 10u8 {
            assert(line_len(s) >= 2 || s.len() == 1);
            if line_len(s) >= 2 {
                assert(s.skip(1)[line_len(s) - 2] == s[line_len(s) - 1]);
            }
        }
    }
}

/// The first index at or after `i` where `s[i..i + 2]` is `": "`.
pub open spec fn colon_space_from(s: Seq<u8>, i: nat) -> Option<nat>
    decreases s.len() - i,
{
    if i + 1 >= s.len() {
        None
    } else if s[i as int] == 58u8 && s[i as int + 1] == 32u8 {
        Some(i)
    } else {
        colon_space_from(s, i + 1)
    }
}

/// The first index `i` where `s[i..i + 2]` is `": "`.
pub open spec fn colon_space(s: Seq<u8>) -> Option<nat> {
    colon_space_from(s, 0)
}

/// An ASCII letter in lower case, every other byte as it is.
pub open spec fn lower(b: u8) -> u8 {
    if 65u8 <= b && b <= 90u8 {
        (b + 32) as u8
    } else {
        b
    }
}

/// `content-length`, the name the reader looks for.
pub open spec fn content_length_name() -> Seq<u8> {
    seq![
        99u8,
        111u8,
        110u8,
        116u8,
        101u8,
        110u8,
        116u8,
        45u8,
        108u8,
        101u8,
        110u8,
        103u8,
        116u8,
        104u8,
    ]
}

/// Whether `name` is `Content-Length` in any letter case
/// (`eq_ignore_ascii_case`).
pub open spec fn is_content_length(name: Seq<u8>) -> bool {
    name.len() == 14 && forall|i: int|
        0 <= i < 14 ==> lower(#[trigger] name[i]) == content_length_name()[i]
}

/// Whether `b` is an ASCII digit.
pub open spec fn is_digit(b: u8) -> bool {
    48u8 <= b && b <= 57u8
}

/// The number the digits `s` spell, read left to right.
pub open spec fn digits_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        digits_val(s.drop_last()) * 10 + (s.last() - 48) as nat
    }
}

/// Whether every byte of `s` is a digit.
pub open spec fn all_digits(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> is_digit(#[trigger] s[i])
}

/// `value` without the `+` a `usize` may begin with.
pub open spec fn unsigned(value: Seq<u8>) -> Seq<u8> {
    if value.len() > 0 && value[0] == 43u8 {
        value.skip(1)
    } else {
        value
    }
}

/// `value.parse::<usize>()`: an optional `+`, then one or more digits, a
/// number that fits.
pub open spec fn parse_usize(value: Seq<u8>) -> Option<usize> {
    let digits = unsigned(value);
    if digits.len() > 0 && all_digits(digits) && digits_val(digits) <= usize::MAX as nat {
        Some(digits_val(digits) as usize)
    } else {
        None
    }
}

/// What `read_raw_frame` makes of one header line (`line` as `read_until`
/// returned it, its newline included).
pub open spec fn line_kind(line: Seq<u8>, utf8: bool) -> Header {
    if !utf8 || line.len() < 2 || line[line.len() - 2] != 13u8 || line[line.len() - 1] != 10u8 {
        Header::Broken
    } else {
        let content = line.take(line.len() - 2);
        if content.len() == 0 {
            Header::End
        } else {
            match colon_space(content) {
                None => Header::Broken,
                Some(i) => {
                    if is_content_length(content.take(i as int)) {
                        match parse_usize(content.skip((i + 2) as int)) {
                            Some(n) => Header::Length(n),
                            None => Header::Broken,
                        }
                    } else {
                        Header::Other
                    }
                },
            }
        }
    }
}

#[verifier::decreases_by]
proof fn scan_from_decreases(input: Seq<u8>, at: nat, size: Option<usize>) {
    if at < input.len() {
        lemma_line_len(input.skip(at as int));
    }
}

/// Reading a frame from `input`, whose header lines start at `at`, with
/// `Content-Length` `size` once a line has named it.
pub open spec fn scan_from(input: Seq<u8>, at: nat, size: Option<usize>) -> Scan
    decreases input.len() - at,
    via scan_from_decreases
{
    if at >= input.len() {
        Scan::Stopped { end: at }
    } else {
        let rest = input.skip(at as int);
        let n = line_len(rest);
        let line = rest.take(n as int);
        match line_kind(line, valid_utf8(line)) {
            Header::Broken => Scan::Stopped { end: at + n },
            Header::Other => if n > 0 {
                scan_from(input, at + n, size)
            } else {
                Scan::Stopped { end: at }
            },
            Header::Length(k) => if n > 0 {
                scan_from(input, at + n, Some(k))
            } else {
                Scan::Stopped { end: at }
            },
            Header::End => match size {
                None => Scan::Stopped { end: at + n },
                Some(k) => if input.len() - (at + n) >= k {
                    Scan::Frame { start: at + n, end: (at + n + k) as nat }
                } else {
                    Scan::ShortBody
                },
            },
        }
    }
}

/// One step of `scan_from`, as the reader takes it: the line is `n` bytes,
/// and what comes next is by its kind.
proof fn lemma_scan_step(input: Seq<u8>, at: nat, size: Option<usize>, kind: Header)
    requires
        at < input.len(),
        kind == line_kind(
            input.skip(at as int).take(line_len(input.skip(at as int)) as int),
            valid_utf8(input.skip(at as int).take(line_len(input.skip(at as int)) as int)),
        ),
    ensures
        ({
            let n = line_len(input.skip(at as int));
            &&& n > 0
            &&& scan_from(input, at, size) == match kind {
                Header::Broken => Scan::Stopped { end: at + n },
                Header::Other => scan_from(input, at + n, size),
                Header::Length(k) => scan_from(input, at + n, Some(k)),
                Header::End => match size {
                    None => Scan::Stopped { end: at + n },
                    Some(k) => if input.len() - (at + n) >= k {
                        Scan::Frame { start: at + n, end: (at + n + k) as nat }
                    } else {
                        Scan::ShortBody
                    },
                },
            }
        }),
{
    lemma_line_len(input.skip(at as int));
    reveal_with_fuel(scan_from, 2);
}

/// Reading a frame from `input`.
pub open spec fn scan(input: Seq<u8>) -> Scan {
    scan_from(input, 0, None)
}

/// No digits, or a byte that is none, or a number past `usize::MAX`: not a
/// `usize`.
proof fn lemma_parse_usize_none(value: Seq<u8>, digits: Seq<u8>)
    requires
        digits == unsigned(value),
        digits.len() == 0 || !all_digits(digits) || digits_val(digits) > usize::MAX as nat,
    ensures
        parse_usize(value) is None,
{
}

/// A longer run of digits is never a smaller number.
proof fn lemma_digits_val_monotonic(s: Seq<u8>, n: nat)
    requires
        n <= s.len(),
        all_digits(s),
    ensures
        digits_val(s.take(n as int)) <= digits_val(s),
    decreases s.len() - n,
{
    if n < s.len() {
        let t = s.take(n as int + 1);
        assert(t.drop_last() =~= s.take(n as int));
        assert(t.last() == s[n as int]);
        assert(is_digit(s[n as int]));
        lemma_digits_val_monotonic(s, n + 1);
        assert(digits_val(t) >= digits_val(s.take(n as int)) * 10);
    } else {
        assert(s.take(n as int) =~= s);
    }
}

// ---------------------------------------------------------------------------
// The stream, and reading a frame from it.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExInput<'a>(Input<'a>);

impl View for Input<'_> {
    type V = Seq<u8>;

    /// The bytes the stream has not yielded yet.
    uninterp spec fn view(&self) -> Seq<u8>;
}

// ---------------------------------------------------------------------------
// Writing and reading agree.
/// `Content-Length: `, how `lsp-server` begins every frame it writes.
pub open spec fn length_prefix() -> Seq<u8> {
    seq![
        67u8,
        111u8,
        110u8,
        116u8,
        101u8,
        110u8,
        116u8,
        45u8,
        76u8,
        101u8,
        110u8,
        103u8,
        116u8,
        104u8,
        58u8,
        32u8,
    ]
}

/// `\r\n`.
pub open spec fn crlf() -> Seq<u8> {
    seq![13u8, 10u8]
}

/// The decimal digits of `n`, as `{n}` writes them.
pub open spec fn decimal(n: nat) -> Seq<u8>
    decreases n,
{
    if n < 10 {
        seq![(48 + n) as u8]
    } else {
        decimal(n / 10).push((48 + n % 10) as u8)
    }
}

/// The header of a frame whose body is `len` bytes.
pub open spec fn frame_header(len: nat) -> Seq<u8> {
    length_prefix() + decimal(len) + crlf() + crlf()
}

/// A frame as `lsp-server` writes it: the header, then the body.
pub open spec fn frame_of(body: Seq<u8>) -> Seq<u8> {
    frame_header(body.len()) + body
}

/// Frames written back to back.
pub open spec fn frames_of(bodies: Seq<Seq<u8>>) -> Seq<u8>
    decreases bodies.len(),
{
    if bodies.len() == 0 {
        Seq::empty()
    } else {
        frame_of(bodies[0]) + frames_of(bodies.skip(1))
    }
}

/// The bodies of the first `count` frames read from `input`, one after the
/// other, each from where the last one ended; fewer when a frame is not
/// whole.
pub open spec fn read_frames(input: Seq<u8>, count: nat) -> Seq<Seq<u8>>
    decreases count,
{
    if count == 0 {
        Seq::empty()
    } else {
        match scan(input) {
            Scan::Frame { start, end } => seq![input.subrange(start as int, end as int)]
                + read_frames(input.skip(end as int), (count - 1) as nat),
            _ => Seq::empty(),
        }
    }
}

/// ASCII is UTF-8.
proof fn lemma_ascii_valid_utf8(bytes: Seq<u8>)
    requires
        forall|i: int| 0 <= i < bytes.len() ==> #[trigger] bytes[i] < 128,
    ensures
        valid_utf8(bytes),
    decreases bytes.len(),
{
    if bytes.len() > 0 {
        assert(bytes[0] < 128);
        assert(vstd::utf8::is_leading_byte_width_1(bytes[0]));
        assert(vstd::utf8::valid_first_scalar(bytes));
        assert(vstd::utf8::pop_first_scalar(bytes) =~= bytes.skip(1));
        assert forall|i: int| 0 <= i < bytes.skip(1).len() implies #[trigger] bytes.skip(1)[i]
            < 128 by {
            assert(bytes.skip(1)[i] == bytes[i + 1]);
        }
        lemma_ascii_valid_utf8(bytes.skip(1));
    }
}

/// A line that has its first newline at `k` is `k + 1` bytes.
proof fn lemma_line_len_at(s: Seq<u8>, k: nat)
    requires
        k < s.len(),
        s[k as int] == 10u8,
        forall|j: int| 0 <= j < k ==> s[j] != 10u8,
    ensures
        line_len(s) == k + 1,
    decreases k,
{
    if k > 0 {
        assert(s[0] != 10u8);
        assert(s.skip(1)[(k - 1) as int] == s[k as int]);
        assert forall|j: int| 0 <= j < k - 1 implies s.skip(1)[j] != 10u8 by {
            assert(s.skip(1)[j] == s[j + 1]);
        }
        lemma_line_len_at(s.skip(1), (k - 1) as nat);
    }
}

/// The first `": "` of `s`, found at `k`, when none starts before it.
proof fn lemma_colon_space_found(s: Seq<u8>, i: nat, k: nat)
    requires
        i <= k,
        k + 1 < s.len(),
        s[k as int] == 58u8,
        s[k as int + 1] == 32u8,
        forall|j: int| i <= j < k ==> s[j] != 58u8,
    ensures
        colon_space_from(s, i) == Some(k),
    decreases k - i,
{
    if i < k {
        assert(s[i as int] != 58u8);
        lemma_colon_space_found(s, i + 1, k);
    }
}

/// Decimal digits are digits, they spell the number, and none is a newline
/// or a carriage return.
proof fn lemma_decimal(n: nat)
    ensures
        decimal(n).len() > 0,
        all_digits(decimal(n)),
        digits_val(decimal(n)) == n,
    decreases n,
{
    if n < 10 {
        let d = decimal(n);
        assert(d.len() == 1);
        assert(d.drop_last() =~= Seq::<u8>::empty());
        assert(d.last() == (48 + n) as u8);
        assert(digits_val(d.drop_last()) == 0);
        assert(digits_val(d) == digits_val(d.drop_last()) * 10 + (d.last() - 48) as nat);
        assert(all_digits(d));
    } else {
        lemma_decimal(n / 10);
        let d = decimal(n);
        let before = decimal(n / 10);
        assert(d.drop_last() =~= before);
        assert(d.last() == (48 + n % 10) as u8);
        assert(n / 10 * 10 + n % 10 == n) by (nonlinear_arith);
        assert(digits_val(d) == digits_val(d.drop_last()) * 10 + (d.last() - 48) as nat);
        assert forall|i: int| 0 <= i < d.len() implies is_digit(#[trigger] d[i]) by {
            if i < before.len() {
                assert(d[i] == before[i]);
            }
        }
    }
}

/// What the reader makes of the first line of a frame: its length.
proof fn lemma_header_line(n: nat)
    requires
        n <= usize::MAX as nat,
    ensures
        ({
            let line = length_prefix() + decimal(n) + crlf();
            &&& forall|more: Seq<u8>| #[trigger] line_len(line + more) == line.len()
            &&& valid_utf8(line)
            &&& line_kind(line, true) == Header::Length(n as usize)
        }),
{
    lemma_decimal(n);
    let d = decimal(n);
    let prefix = length_prefix();
    let content = prefix + d;
    let line = content + crlf();
    assert(line.len() == 16 + d.len() + 2);
    // Every byte is ASCII, and the only newline is the last.
    assert forall|i: int| 0 <= i < line.len() implies #[trigger] line[i] < 128 by {
        if i < 16 {
            assert(line[i] == prefix[i]);
        } else if i < 16 + d.len() {
            assert(line[i] == d[i - 16]);
            assert(is_digit(d[i - 16]));
        }
    }
    lemma_ascii_valid_utf8(line);
    assert forall|more: Seq<u8>| #[trigger] line_len(line + more) == line.len() by {
        assert((line + more)[line.len() - 1] == 10u8);
        assert forall|j: int| 0 <= j < line.len() - 1 implies (line + more)[j] != 10u8 by {
            if j < 16 {
                assert((line + more)[j] == prefix[j]);
            } else if j < 16 + d.len() {
                assert((line + more)[j] == d[j - 16]);
                assert(is_digit(d[j - 16]));
            }
        }
        lemma_line_len_at(line + more, (line.len() - 1) as nat);
    }
    // The line, as the reader classifies it.
    assert(line[line.len() - 2] == 13u8);
    assert(line[line.len() - 1] == 10u8);
    assert(line.take(line.len() - 2) =~= content);
    assert(content[14] == 58u8 && content[15] == 32u8);
    assert forall|j: int| 0 <= j < 14 implies content[j] != 58u8 by {
        assert(content[j] == prefix[j]);
    }
    lemma_colon_space_found(content, 0, 14);
    assert(content.take(14) =~= prefix.take(14));
    assert(is_content_length(content.take(14))) by {
        assert forall|i: int| 0 <= i < 14 implies lower(#[trigger] content.take(14)[i])
            == content_length_name()[i] by {
            assert(content.take(14)[i] == prefix[i]);
        }
    }
    assert(content.skip(16) =~= d);
    assert(d[0] != 43u8);
    assert(unsigned(d) =~= d);
    assert(digits_val(d) <= usize::MAX as nat);
}

/// A frame as `lsp-server` writes it is read as one whole frame whose body
/// is the body, whatever follows it: nothing of the next frame is taken.
#[verifier::spinoff_prover]
pub proof fn lemma_frame_scan(body: Seq<u8>, rest: Seq<u8>)
    requires
        body.len() <= usize::MAX as nat,
    ensures
        ({
            let input = frame_of(body) + rest;
            let start = frame_header(body.len()).len();
            &&& scan(input) == Scan::Frame { start, end: start + body.len() }
            &&& input.subrange(start as int, (start + body.len()) as int) == body
            &&& input.skip((start + body.len()) as int) == rest
        }),
{
    let n = body.len();
    lemma_header_line(n);
    let line = length_prefix() + decimal(n) + crlf();
    let input = frame_of(body) + rest;
    assert(input =~= (line + crlf()) + (body + rest));
    // The first line.
    assert(input.skip(0) == input);
    assert(input.skip(0).take(line.len() as int) =~= line);
    assert(input =~= line + (crlf() + (body + rest)));
    lemma_step_first(input, line, n);
    // The blank line.
    let blank = input.skip(line.len() as int);
    assert(blank =~= crlf() + (body + rest));
    lemma_line_len_at(blank, 1);
    assert(blank.take(2) =~= crlf());
    assert forall|i: int| 0 <= i < crlf().len() implies #[trigger] crlf()[i] < 128 by {}
    lemma_ascii_valid_utf8(crlf());
    assert(line_kind(crlf(), true) == Header::End);
    lemma_scan_step(input, line.len(), Some(n as usize), Header::End);
    assert(input.len() - (line.len() + 2) >= n);
    let start = frame_header(n).len();
    assert(start == line.len() + 2);
    assert(input.subrange(start as int, (start + n) as int) =~= body);
    assert(input.skip((start + n) as int) =~= rest);
}

/// The first step of reading `input`, which begins with `line`.
proof fn lemma_step_first(input: Seq<u8>, line: Seq<u8>, n: nat)
    requires
        n <= usize::MAX as nat,
        line == length_prefix() + decimal(n) + crlf(),
        input.take(line.len() as int) =~= line,
        input.len() > line.len(),
        input.skip(0) == input,
        line_len(input) == line.len(),
        valid_utf8(line),
        line_kind(line, true) == Header::Length(n as usize),
    ensures
        scan(input) == scan_from(input, line.len(), Some(n as usize)),
{
    lemma_scan_step(input, 0, None, Header::Length(n as usize));
}

/// Frames written back to back read back as the same bodies, in order, and
/// then the input is at its end: no frame is read into the next, and none is
/// invented.
pub proof fn lemma_frames_round_trip(bodies: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < bodies.len() ==> (#[trigger] bodies[i]).len() <= usize::MAX as nat,
    ensures
        read_frames(frames_of(bodies), bodies.len()) == bodies,
        scan(Seq::<u8>::empty()) == (Scan::Stopped { end: 0nat }),
    decreases bodies.len(),
{
    reveal_with_fuel(scan_from, 2);
    if bodies.len() > 0 {
        let rest = frames_of(bodies.skip(1));
        lemma_frame_scan(bodies[0], rest);
        assert forall|i: int| 0 <= i < bodies.skip(1).len() implies (#[trigger] bodies.skip(
            1,
        )[i]).len() <= usize::MAX as nat by {
            assert(bodies.skip(1)[i] == bodies[i + 1]);
        }
        lemma_frames_round_trip(bodies.skip(1));
        assert(read_frames(frames_of(bodies), bodies.len()) =~= seq![bodies[0]] + read_frames(
            rest,
            (bodies.len() - 1) as nat,
        ));
        assert(bodies =~= seq![bodies[0]] + bodies.skip(1));
    }
}

// ---------------------------------------------------------------------------
// The bodies of frames written back to back.
/// The byte sequences of `bodies`.
pub open spec fn views(bodies: Seq<Vec<u8>>) -> Seq<Seq<u8>> {
    bodies.map_values(|body: Vec<u8>| body@)
}

/// Fewer frames read is a prefix of more, and once a count reads fewer
/// frames than it asks for, every larger count reads the same.
proof fn lemma_read_frames_prefix(input: Seq<u8>, a: nat, b: nat)
    requires
        a <= b,
    ensures
        read_frames(input, a).len() <= a,
        read_frames(input, a).len() <= read_frames(input, b).len(),
        read_frames(input, a) == read_frames(input, b).take(read_frames(input, a).len() as int),
        read_frames(input, a).len() < a ==> read_frames(input, b) == read_frames(input, a),
    decreases a,
{
    if a > 0 {
        if let Scan::Frame { start, end } = scan(input) {
            let next = input.skip(end as int);
            lemma_read_frames_prefix(next, (a - 1) as nat, (b - 1) as nat);
            let body = seq![input.subrange(start as int, end as int)];
            assert(read_frames(input, a) == body + read_frames(next, (a - 1) as nat));
            assert(read_frames(input, b) == body + read_frames(next, (b - 1) as nat));
            let x = read_frames(next, (a - 1) as nat);
            let y = read_frames(next, (b - 1) as nat);
            assert(x == y.take(x.len() as int));
            assert(body + x =~= (body + y).take(1 + x.len() as int));
        }
    }
}

/// Frames written back to back read back as the same bodies, whatever
/// count past them is asked for: the input then ends.
#[verifier::rlimit(40)]
proof fn lemma_frames_then_end(bodies: Seq<Seq<u8>>, extra: nat)
    requires
        forall|i: int| 0 <= i < bodies.len() ==> (#[trigger] bodies[i]).len() <= usize::MAX as nat,
    ensures
        read_frames(frames_of(bodies), bodies.len() + extra) == bodies,
    decreases bodies.len(),
{
    let k = (bodies.len() + extra) as nat;
    if bodies.len() == 0 {
        if extra > 0 {
            lemma_frames_round_trip(bodies);
            assert(frames_of(bodies) == Seq::<u8>::empty());
            assert(read_frames(Seq::<u8>::empty(), k) == Seq::<Seq<u8>>::empty());
        }
    } else {
        let rest = frames_of(bodies.skip(1));
        let tail = bodies.skip(1);
        lemma_frame_scan(bodies[0], rest);
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).len()
            <= usize::MAX as nat by {
            assert(tail[i] == bodies[i + 1]);
        }
        lemma_frames_then_end(tail, extra);
        assert(frames_of(bodies) == frame_of(bodies[0]) + rest);
        assert((k - 1) as nat == tail.len() + extra);
        assert(read_frames(frames_of(bodies), k) == seq![bodies[0]] + read_frames(
            rest,
            (k - 1) as nat,
        ));
        assert(bodies =~= seq![bodies[0]] + tail);
    }
}

/// Whether `found` are all the frames of `input` read one after the other:
/// one per frame, and no frame after the last.
pub open spec fn all_frames(input: Seq<u8>, found: Seq<Seq<u8>>) -> bool {
    &&& read_frames(input, found.len()) == found
    &&& read_frames(input, found.len() + 1) == found
}

/// The bodies of frames written back to back, read as one frame after the
/// other, are those bodies, in order: `read_bodies` of `frames_of(bodies)`
/// gives `bodies` back, when the stream gives its bytes without an error.
pub proof fn lemma_bodies_round_trip(bodies: Seq<Seq<u8>>, found: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < bodies.len() ==> (#[trigger] bodies[i]).len() <= usize::MAX as nat,
        all_frames(frames_of(bodies), found),
    ensures
        found == bodies,
{
    let x = frames_of(bodies);
    let (m, n) = (found.len(), bodies.len());
    lemma_frames_then_end(bodies, 0);
    lemma_frames_then_end(bodies, 1);
    if m < n {
        lemma_read_frames_prefix(x, m + 1, n);
    } else if m > n {
        lemma_read_frames_prefix(x, n + 1, m);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Input, read_bodies, read_raw};
    use lsp_server::Message;
    use std::io::{self, Cursor};

    /// What `Message::read` made of a stream: the message, the end, or the
    /// kind of error.
    fn outcome(read: io::Result<Option<Message>>) -> String {
        match read {
            Ok(Some(message)) => format!("{message:?}"),
            Ok(None) => "end".to_owned(),
            Err(err) => format!("error {:?}", err.kind()),
        }
    }

    /// lsp-server 0.10.0 reading `input` itself: its outcome, and how many
    /// bytes it consumed.
    fn reference(input: &[u8]) -> (String, u64) {
        let mut stream = Cursor::new(input);
        let read = Message::read(&mut stream);
        (outcome(read), stream.position())
    }

    /// The server's way: `read_raw` takes the frame's bytes from the stream,
    /// and lsp-server parses them from memory.
    fn ours(input: &[u8]) -> (String, u64) {
        let mut stream = Cursor::new(input);
        let read = match read_raw(&mut Input::new(&mut stream)) {
            Ok((raw, _)) => outcome(Message::read(&mut Cursor::new(&raw[..]))),
            Err(err) => format!("error {:?}", err.kind()),
        };
        (read, stream.position())
    }

    /// A small deterministic generator (xorshift), so the cases repeat.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self, below: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % below as u64).unwrap_or(0)
        }
    }

    /// Random header lines and bodies: `scan` is how lsp-server 0.10.0 frames
    /// (`read_msg_text`), so reading a frame's bytes with `read_raw` and
    /// parsing them gives what lsp-server gives reading the stream itself, and
    /// a whole message leaves the stream at the same byte (#2631).
    #[test]
    fn read_raw_frames_as_lsp_server_reads_the_stream() {
        let bodies: [&[u8]; 6] = [
            br#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#,
            br#"{"jsonrpc":"2.0","id":1,"method":"shutdown"}"#,
            br#"{"jsonrpc":"2.0","id":2,"result":null}"#,
            b"not json",
            b"",
            b"\xff\xfe",
        ];
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..20_000 {
            let body = bodies[rng.next(bodies.len())];
            let mut input: Vec<u8> = Vec::new();
            for _ in 0..rng.next(4) {
                let length = match rng.next(4) {
                    0 => body.len(),
                    1 => body.len() + rng.next(3),
                    2 => body.len().saturating_sub(rng.next(3)),
                    _ => rng.next(64),
                };
                let line: Vec<u8> = match rng.next(11) {
                    0 => format!("Content-Length: {length}\r\n").into_bytes(),
                    1 => format!("content-LENGTH: {length}\r\n").into_bytes(),
                    2 => format!("Content-Length: +{length}\r\n").into_bytes(),
                    3 => format!("Content-Length:{length}\r\n").into_bytes(),
                    4 => b"Content-Type: application/vscode-jsonrpc; charset=utf-8\r\n".to_vec(),
                    5 => format!("Content-Length: {length}\n").into_bytes(),
                    6 => b"X-Other: a: b\r\n".to_vec(),
                    7 => b"no colon\r\n".to_vec(),
                    8 => b"Content-Length: 99999999999999999999999\r\n".to_vec(),
                    9 => b"\xff: 1\r\n".to_vec(),
                    _ => format!("Content-Length: {length}x\r\n").into_bytes(),
                };
                input.extend_from_slice(&line);
            }
            if rng.next(5) != 0 {
                input.extend_from_slice(b"\r\n");
            }
            input.extend_from_slice(body);
            if rng.next(2) == 0 {
                input.extend_from_slice(b"Content-Length: 2\r\n\r\n{}");
            }
            let (expected, consumed) = reference(&input);
            let (got, position) = ours(&input);
            assert_eq!(got, expected, "{:?}", String::from_utf8_lossy(&input));
            if !expected.starts_with("error") {
                assert_eq!(position, consumed, "{:?}", String::from_utf8_lossy(&input));
            }
        }
    }

    /// `read_bodies` gives back the bodies of frames written as lsp-server
    /// writes them, and stops at the first that is not whole.
    #[test]
    fn read_bodies_gives_back_what_was_written() {
        let mut written = Vec::new();
        for text in ["{}", "", r#"{"a":"é"}"#] {
            Message::Notification(lsp_server::Notification::new(
                "x".to_owned(),
                serde_json::json!(text),
            ))
            .write(&mut written)
            .unwrap_or_else(|err| panic!("{err}"));
        }
        let mut bytes = &written[..];
        let (bodies, clean) = read_bodies(&mut Input::new(&mut bytes));
        assert!(clean);
        assert_eq!(bodies.len(), 3);
        written.extend_from_slice(b"Content-Length: 10\r\n\r\n{}");
        let mut bytes = &written[..];
        let (bodies, _) = read_bodies(&mut Input::new(&mut bytes));
        assert_eq!(bodies.len(), 3);
    }
}
