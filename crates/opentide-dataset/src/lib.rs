//! The datasets opentide compiles in, compressed at build time and decoded
//! once per process, on first use (#1743).
//!
//! A vocabulary, a language catalog or a template used to be `include_str!`d as
//! plain text. Plain text puts the words of every security vocabulary (stealer
//! names, injection API names, miner domains) into every binary, where antivirus
//! heuristics read them as the binary's own. Each dataset is now one blob,
//! written by its crate's build script (`build`) and decoded here:
//!
//! ```text
//! "OTD" | version (1) | kind (1) | raw length (u32, little endian) | zstd frame
//! ```
//!
//! - `kind` 0 is the dataset's text; kind 1 is its pre-parsed form, a model
//!   serialised with postcard (the build script parsed the TOML once).
//! - The frame is zstd at a high level, one dataset to a frame, so a command decodes only the datasets it reads.
//! - The decoder is `ruzstd`, pure Rust: `wasm32-unknown-unknown` and
//!   `wasm32-wasip1` build it with no C toolchain.
//!
//! This is compression, not obfuscation: no key, no XOR, no packer, and code is
//! never compressed. `docs/internal/datasets.md` describes the format, the
//! decoder and the measurements.
//!
//! A crate that compiles a dataset in has a `build.rs` that calls
//! `build::Datasets` (the `encode` feature, as a build dependency) and reads
//! the blob with [`text!`] or [`value!`], each decoded once and shared.
//!
//! Proved with Verus (#2610, `.agents/skills/verus/SKILL.md`): for any input of
//! any length, [`raw_len`] (and every decode) reads the header from the first
//! [`HEADER_LEN`] bytes alone and never panics (`read_blob`); the header
//! `header_bytes` writes, which the build's encoder writes before the frame,
//! reads back as the kind and length it was given, whatever frame follows
//! (`lemma_header_round_trip`); and [`decode`] returns bytes only when they are
//! as many as the header states (`cargo xtask verify`). The zstd decoder is
//! trusted to turn the frame into bytes (`inflate`, docs/internal/proofs.md). A
//! normal build erases the specs and proofs.

use serde::de::DeserializeOwned;
use std::io::Read;
use vstd::prelude::*;

#[cfg(feature = "encode")]
pub mod build;

/// A blob that does not decode. Compiled-in blobs are written by the build
/// script that checks them, so this is for tools that read a blob from
/// elsewhere, and for the tests.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DatasetError {
    /// The blob is shorter than a header, or does not start with the magic.
    #[error("not a dataset blob")]
    NotABlob,
    /// A container version this decoder does not read.
    #[error("dataset container version {0}, this decoder reads {VERSION}")]
    Version(u8),
    /// The header's kind byte is none of the known kinds.
    #[error("unknown dataset kind {0}")]
    UnknownKind(u8),
    /// The blob holds another kind than the caller asked for.
    #[error("the blob holds {found:?}, not {wanted:?}")]
    WrongKind {
        /// What the caller asked for.
        wanted: Kind,
        /// What the header says.
        found: Kind,
    },
    /// The zstd frame is damaged or truncated.
    #[error("zstd frame: {0}")]
    Frame(String),
    /// The frame decoded to another length than the header's.
    #[error("decoded {actual} bytes, the header says {expected}")]
    Length {
        /// The header's raw length.
        expected: usize,
        /// What the frame decoded to.
        actual: usize,
    },
    /// A text blob that is not UTF-8.
    #[error("the text is not UTF-8")]
    Utf8,
    /// A postcard blob that does not read as the model asked for.
    #[error("postcard: {0}")]
    Postcard(String),
}

/// The most bytes [`decode`] reserves before it has decoded any: what the header says is taken
/// on trust no further.
const MAX_RESERVE: usize = 16 * 1024 * 1024;

/// The blob's first bytes.
#[verus_verify]
pub const MAGIC: [u8; 3] = *b"OTD";

/// The container's version, the byte after the magic.
#[verus_verify]
pub const VERSION: u8 = 1;

/// The container's header: magic, version, kind, raw length.
#[verus_verify]
pub const HEADER_LEN: usize = 9;

/// What a blob holds.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    /// The dataset's own text (UTF-8).
    Text,
    /// A model, serialised with postcard.
    Postcard,
}

#[verus_verify]
impl Kind {
    /// The byte the header holds for this kind.
    #[must_use]
    #[verus_spec(r => ensures r == kind_byte(self))]
    pub const fn byte(self) -> u8 {
        match self {
            Self::Text => 0,
            Self::Postcard => 1,
        }
    }

    #[verus_spec(r => ensures r == kind_of(byte))]
    const fn from_byte(byte: u8) -> Option<Self> {
        match byte {
            0 => Some(Self::Text),
            1 => Some(Self::Postcard),
            _ => None,
        }
    }
}

/// The header of a blob of `kind` holding `len` raw bytes, as the build's
/// encoder writes it before the zstd frame.
#[must_use]
#[expect(clippy::cast_possible_truncation, reason = "each byte is below 256")]
#[verus_spec(r => ensures r@ == written(kind, len))]
pub fn header_bytes(kind: Kind, len: u32) -> [u8; HEADER_LEN] {
    let r = [
        MAGIC[0],
        MAGIC[1],
        MAGIC[2],
        VERSION,
        kind.byte(),
        (len % 256) as u8,
        (len / 256 % 256) as u8,
        (len / 65536 % 256) as u8,
        (len / 16_777_216) as u8,
    ];
    proof! { assert(r@ =~= written(kind, len)); }
    r
}

/// The raw length the header of `blob` states, without decoding it.
///
/// # Errors
///
/// `blob` is not a dataset blob.
#[verus_spec(r =>
    ensures
        r == (match read_blob(blob@) {
            Ok((_, len)) => Ok(len),
            Err(error) => Err::<usize, DatasetError>(error),
        }),
)]
pub fn raw_len(blob: &[u8]) -> Result<usize, DatasetError> {
    match header(blob) {
        Ok((_, len)) => Ok(len),
        Err(error) => Err(error),
    }
}

/// The kind and raw length the header of `blob` states: read from its first
/// [`HEADER_LEN`] bytes alone, for any `blob`.
#[verus_spec(r => ensures r == read_blob(blob@))]
fn header(blob: &[u8]) -> Result<(Kind, usize), DatasetError> {
    if blob.len() < HEADER_LEN {
        return Err(DatasetError::NotABlob);
    }
    if blob[0] != MAGIC[0] || blob[1] != MAGIC[1] || blob[2] != MAGIC[2] {
        return Err(DatasetError::NotABlob);
    }
    if blob[3] != VERSION {
        return Err(DatasetError::Version(blob[3]));
    }
    let Some(kind) = Kind::from_byte(blob[4]) else {
        return Err(DatasetError::UnknownKind(blob[4]));
    };
    let len = u32::from(blob[5])
        + 256 * u32::from(blob[6])
        + 65536 * u32::from(blob[7])
        + 16_777_216 * u32::from(blob[8]);
    Ok((kind, len as usize))
}

/// The first `len + 1` bytes `frame` decodes to (fewer when it holds fewer),
/// or why it does not decode. Trusted adapter (docs/internal/proofs.md):
/// `ruzstd`'s streaming decoder turns the frame into its bytes, and
/// `Read::take` stops one byte past `len`, so a crafted length neither
/// reserves nor decodes more than that.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r is Ok ==> r->Ok_0@ == inflated(frame@).take(
            if inflated(frame@).len() <= len { inflated(frame@).len() as int } else { len + 1 },
        ),
)]
fn inflate(frame: &[u8], len: usize) -> Result<Vec<u8>, DatasetError> {
    let mut frame = frame;
    let mut decoder = ruzstd::decoding::StreamingDecoder::new(&mut frame)
        .map_err(|error| DatasetError::Frame(error.to_string()))?;
    // The header's length is not trusted: a crafted one must not make a reservation that aborts
    // the process (or panics, on wasm32), nor let a frame decode past the length it states. The
    // largest dataset is 3.4 MB; the vector grows from the reservation if a blob is larger.
    let mut out = Vec::with_capacity(len.min(MAX_RESERVE));
    std::io::Read::take(&mut decoder, len as u64 + 1)
        .read_to_end(&mut out)
        .map_err(|error| DatasetError::Frame(error.to_string()))?;
    Ok(out)
}

/// The bytes of `blob`, decoded; `kind` is what the caller expects it to hold.
///
/// Proved: bytes come back only from a blob whose header states `kind` and
/// exactly as many bytes as the frame decodes to; the length is checked
/// before the bytes are returned.
///
/// # Errors
///
/// The blob is damaged, of another kind, or of another version.
#[verus_spec(r =>
    ensures
        r is Ok ==> read_blob(blob@) == Ok::<(Kind, usize), DatasetError>(
            (kind, r->Ok_0@.len() as usize),
        ),
        r is Ok ==> r->Ok_0@ == inflated(blob@.skip(HEADER_LEN as int)),
)]
pub fn decode(blob: &[u8], kind: Kind) -> Result<Vec<u8>, DatasetError> {
    let (found, len) = header(blob)?;
    // `Kind`'s bytes are distinct: the comparison the proof reads.
    if found.byte() != kind.byte() {
        return Err(DatasetError::WrongKind {
            wanted: kind,
            found,
        });
    }
    let out = inflate(&blob[HEADER_LEN..], len)?;
    if out.len() != len {
        return Err(DatasetError::Length {
            expected: len,
            actual: out.len(),
        });
    }
    Ok(out)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The byte the header holds for `kind`.
pub open spec fn kind_byte(kind: Kind) -> u8 {
    match kind {
        Kind::Text => 0,
        Kind::Postcard => 1,
    }
}

/// The kind a header's byte names, if any.
pub open spec fn kind_of(byte: u8) -> Option<Kind> {
    if byte == 0 {
        Some(Kind::Text)
    } else if byte == 1 {
        Some(Kind::Postcard)
    } else {
        None
    }
}

/// `DatasetError`'s variants, which the contracts name. Declared outside
/// `verus!`, as its `thiserror` derive is plain code.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExDatasetError(DatasetError);


/// The four bytes `b`, little endian.
pub open spec fn le32(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as int + 256 * b1 as int + 65536 * b2 as int + 16_777_216 * b3 as int) as u32
}

/// The header the build writes for a blob of `kind` holding `len` raw bytes:
/// the magic, the version, the kind's byte, then `len` little endian.
pub open spec fn written(kind: Kind, len: u32) -> Seq<u8> {
    seq![
        MAGIC[0],
        MAGIC[1],
        MAGIC[2],
        VERSION,
        kind_byte(kind),
        (len % 256) as u8,
        (len / 256 % 256) as u8,
        (len / 65536 % 256) as u8,
        (len / 16_777_216) as u8,
    ]
}

/// What a header of nine bytes says: the kind and the raw length, or why it
/// is not one.
pub open spec fn read_header(head: Seq<u8>) -> Result<(Kind, usize), DatasetError> {
    if head[0] != MAGIC[0] || head[1] != MAGIC[1] || head[2] != MAGIC[2] {
        Err(DatasetError::NotABlob)
    } else if head[3] != VERSION {
        Err(DatasetError::Version(head[3]))
    } else if kind_of(head[4]) is None {
        Err(DatasetError::UnknownKind(head[4]))
    } else {
        Ok((kind_of(head[4])->0, le32(head[5], head[6], head[7], head[8]) as usize))
    }
}

/// What the header of `blob` says, from its first [`HEADER_LEN`] bytes alone.
pub open spec fn read_blob(blob: Seq<u8>) -> Result<(Kind, usize), DatasetError> {
    if blob.len() < HEADER_LEN {
        Err(DatasetError::NotABlob)
    } else {
        read_header(blob.take(HEADER_LEN as int))
    }
}

/// The header the build writes, followed by any frame, reads back as the
/// kind and the length it was written with.
pub proof fn lemma_header_round_trip(kind: Kind, len: u32, frame: Seq<u8>)
    ensures
        read_blob(written(kind, len) + frame) == Ok::<(Kind, usize), DatasetError>(
            (kind, len as usize),
        ),
{
    let blob = written(kind, len) + frame;
    assert(blob.take(HEADER_LEN as int) =~= written(kind, len));
    assert(le32(
        (len % 256) as u8,
        (len / 256 % 256) as u8,
        (len / 65536 % 256) as u8,
        (len / 16_777_216) as u8,
    ) == len);
}

/// The bytes a zstd frame decodes to, up to its end or its first damage.
pub uninterp spec fn inflated(frame: Seq<u8>) -> Seq<u8>;

} // verus!

/// A text blob, decoded.
///
/// # Errors
///
/// As [`decode`], or the text is not UTF-8.
pub fn text(blob: &[u8]) -> Result<String, DatasetError> {
    String::from_utf8(decode(blob, Kind::Text)?).map_err(|_| DatasetError::Utf8)
}

/// A pre-parsed blob, read as the model `T` its build script serialised.
///
/// # Errors
///
/// As [`decode`], or the bytes are not a `T`.
pub fn value<T: DeserializeOwned>(blob: &[u8]) -> Result<T, DatasetError> {
    postcard::from_bytes(&decode(blob, Kind::Postcard)?)
        .map_err(|error| DatasetError::Postcard(error.to_string()))
}

/// What [`text!`] calls: the text of a blob the build script wrote and
/// decoded once already (a blob that does not decode fails that build, so
/// the panic is for a binary whose own bytes were damaged, never for a user's
/// document).
#[doc(hidden)]
#[must_use]
pub fn compiled_text(name: &str, blob: &[u8]) -> String {
    text(blob).unwrap_or_else(|error| panic!("{name}: {error}"))
}

/// What [`value!`] calls: the model of a blob the build script wrote.
#[doc(hidden)]
#[must_use]
pub fn compiled_value<T: DeserializeOwned>(name: &str, blob: &[u8]) -> T {
    value(blob).unwrap_or_else(|error| panic!("{name}: {error}"))
}

/// What a table of datasets holds for each: a function that decodes the text on its first call
/// (a closure that calls `opentide_dataset::text!` with its path).
pub type TextFn = fn() -> &'static str;

/// The text of the dataset `$name` that the calling crate's `build.rs` wrote
/// (`build::Datasets::text`): decoded on first use, once per process, and
/// shared for the life of the process (`&'static str`).
#[macro_export]
macro_rules! text {
    ($name:literal) => {{
        static CELL: ::std::sync::OnceLock<::std::string::String> = ::std::sync::OnceLock::new();
        CELL.get_or_init(|| {
            $crate::compiled_text(
                $name,
                include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".otd")),
            )
        })
        .as_str()
    }};
}

/// The text of the blob `$name` that the calling crate's `build.rs` wrote itself
/// (`build::Datasets::text_named`): a text the build derived from a dataset, not a file of the assets
/// root (`text!` names those, and `text_from_sources` finds them). Decoded on first use, once per
/// process, and shared (`&'static str`).
#[macro_export]
macro_rules! text_blob {
    ($name:literal) => {{
        static CELL: ::std::sync::OnceLock<::std::string::String> = ::std::sync::OnceLock::new();
        CELL.get_or_init(|| {
            $crate::compiled_text(
                $name,
                include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".otd")),
            )
        })
        .as_str()
    }};
}

/// The model `$ty` of the dataset `$name` that the calling crate's `build.rs`
/// wrote pre-parsed (`build::Datasets::value`): decoded on first use, once
/// per process, and shared (`&'static $ty`).
#[macro_export]
macro_rules! value {
    ($ty:ty, $name:literal) => {{
        static CELL: ::std::sync::OnceLock<$ty> = ::std::sync::OnceLock::new();
        CELL.get_or_init(|| {
            $crate::compiled_value::<$ty>(
                $name,
                include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".otd")),
            )
        })
    }};
}

/// The blob `$name` that the calling crate's `build.rs` wrote with
/// `build::Datasets::value`, as bytes, for [`compiled_value`].
#[macro_export]
macro_rules! blob {
    ($name:literal) => {
        include_bytes!(concat!(env!("OUT_DIR"), "/", $name, ".otd")).as_slice()
    };
}

#[cfg(test)]
mod tests {
    use super::{
        DatasetError, HEADER_LEN, Kind, MAGIC, MAX_RESERVE, VERSION, compiled_text, compiled_value,
        decode, inflate, raw_len, text, value,
    };

    /// A blob of `kind` stating `len` raw bytes, around a zstd frame of `bytes`.
    fn blob(kind: u8, len: u32, bytes: &[u8]) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        out.push(VERSION);
        out.push(kind);
        out.extend_from_slice(&len.to_le_bytes());
        out.extend(zstd::encode_all(bytes, 3).unwrap());
        out
    }

    fn whole(kind: Kind, bytes: &[u8]) -> Vec<u8> {
        blob(kind.byte(), u32::try_from(bytes.len()).unwrap(), bytes)
    }

    /// What a crafted header may make `inflate` reserve: exactly 16 MiB, however much the header
    /// states, and the stated length itself when that is less.
    #[test]
    fn the_reservation_before_decoding_is_the_header_length_up_to_16_mib() {
        assert_eq!(MAX_RESERVE, 16 * 1024 * 1024);
        let frame = zstd::encode_all(&b"tiny"[..], 3).unwrap();
        let huge = inflate(&frame, u32::MAX as usize).unwrap();
        assert_eq!(huge, b"tiny");
        // `==`, not `>=`: a larger reservation than the cap is a bug too.
        assert_eq!(huge.capacity(), MAX_RESERVE);
        let small = inflate(&frame, 100).unwrap();
        assert_eq!(small.capacity(), 100);
        // Above the 1 MiB a smaller reservation would hold, a real blob of that size fills the
        // reservation exactly: nothing grows it.
        let two_mib = vec![7_u8; 2 * 1024 * 1024];
        let frame = zstd::encode_all(&two_mib[..], 3).unwrap();
        let out = inflate(&frame, two_mib.len()).unwrap();
        assert_eq!(out, two_mib);
        assert_eq!(out.capacity(), two_mib.len());
    }

    /// What `text!` and `value!` call: the decoded text and model, or a panic that names the
    /// dataset.
    #[test]
    fn the_compiled_readers_return_the_data_or_panic_naming_it() {
        let words = whole(Kind::Text, b"lsass\n");
        assert_eq!(compiled_text("words", &words), "lsass\n");
        let model = postcard::to_stdvec(&7_u32).unwrap();
        assert_eq!(
            compiled_value::<u32>("seven", &whole(Kind::Postcard, &model)),
            7
        );
        let caught =
            std::panic::catch_unwind(|| compiled_text("words", b"not a blob")).unwrap_err();
        let message = caught.downcast_ref::<String>().unwrap();
        assert!(message.starts_with("words: "), "{message}");
    }

    #[test]
    fn a_text_and_a_model_read_back() {
        let words = whole(Kind::Text, "mimikatz\nlsass\n".as_bytes());
        assert_eq!(raw_len(&words), Ok(15));
        assert_eq!(text(&words).unwrap(), "mimikatz\nlsass\n");
        let model = postcard::to_stdvec(&(7_u32, "seven".to_owned())).unwrap();
        let model = whole(Kind::Postcard, &model);
        assert_eq!(
            value::<(u32, String)>(&model).unwrap(),
            (7, "seven".to_owned())
        );
    }

    #[test]
    fn a_blob_with_a_damaged_header_is_refused() {
        let good = whole(Kind::Text, b"x");
        assert_eq!(
            raw_len(&good[..HEADER_LEN - 1]),
            Err(DatasetError::NotABlob)
        );
        let mut magic = good.clone();
        magic[0] = b'X';
        assert_eq!(raw_len(&magic), Err(DatasetError::NotABlob));
        let mut version = good.clone();
        version[3] = VERSION + 1;
        assert_eq!(raw_len(&version), Err(DatasetError::Version(VERSION + 1)));
        let mut kind = good;
        kind[4] = 9;
        assert_eq!(raw_len(&kind), Err(DatasetError::UnknownKind(9)));
    }

    #[test]
    fn a_blob_of_another_kind_is_refused() {
        let words = whole(Kind::Text, b"x");
        assert_eq!(
            decode(&words, Kind::Postcard),
            Err(DatasetError::WrongKind {
                wanted: Kind::Postcard,
                found: Kind::Text,
            })
        );
    }

    #[test]
    fn a_frame_shorter_or_longer_than_its_header_is_refused() {
        // A crafted length is not trusted either way: the decoder reads one
        // byte past it at most, and the lengths must agree.
        assert_eq!(
            decode(&blob(0, 5, b"abc"), Kind::Text),
            Err(DatasetError::Length {
                expected: 5,
                actual: 3
            })
        );
        assert_eq!(
            decode(&blob(0, 2, b"abc"), Kind::Text),
            Err(DatasetError::Length {
                expected: 2,
                actual: 3
            })
        );
        assert_eq!(
            decode(&blob(0, u32::MAX, b"abc"), Kind::Text),
            Err(DatasetError::Length {
                expected: u32::MAX as usize,
                actual: 3
            })
        );
    }

    #[test]
    fn a_damaged_frame_or_text_is_refused() {
        let mut frame = whole(Kind::Text, b"abc");
        frame.truncate(HEADER_LEN + 2);
        assert!(matches!(
            decode(&frame, Kind::Text),
            Err(DatasetError::Frame(_))
        ));
        assert_eq!(
            text(&whole(Kind::Text, &[0xff, 0xfe])),
            Err(DatasetError::Utf8)
        );
        assert!(matches!(
            value::<String>(&whole(Kind::Postcard, &[0xff])),
            Err(DatasetError::Postcard(_))
        ));
    }
}
