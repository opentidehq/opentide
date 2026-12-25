//! The shared I/O-free types every opentide engine crate builds on: language
//! ids, positions and spans, diagnostics and their codes.
//!
//! Names use `opentide`, never `otide`.
//!
//! Internal to opentide, with no stability promise: depend on the
//! [`opentide`](https://docs.rs/opentide) crate, its Rust SDK, instead.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#![expect(
    missing_docs,
    reason = "imported from language-server with public items undocumented: crates/AGENTS.md, Lints"
)]

use serde::{Deserialize, Serialize};
use std::fmt;
use thiserror::Error;
use vstd::prelude::*;
// The proofs read `opentide_spec` in ghost code alone, which a build erases.
use opentide_spec as _;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

/// The version a build of opentide reports, in SemVer (`1.0.0`, `1.0.0-rc.1`):
/// `OPENTIDE_BUILD_VERSION` when the build sets it, otherwise the crate's own.
///
/// A release candidate's crates on crates.io carry its version, but the
/// binaries and the wheel are built from the branch, whose workspace keeps the
/// release's `X.Y.Z`; the release train sets `OPENTIDE_BUILD_VERSION` for them (the
/// binaries' environment, the wheel's `.cargo/config.toml`), so that every
/// channel names the candidate. The analysis engine, the language
/// server and their `--version` report this value.
pub const VERSION: &str = reported_version(
    option_env!("OPENTIDE_BUILD_VERSION"),
    env!("CARGO_PKG_VERSION"),
);

/// `from_build` when the build set a version, else `package`; an empty value
/// counts as not set.
const fn reported_version(from_build: Option<&'static str>, package: &'static str) -> &'static str {
    match from_build {
        Some(version) if !version.is_empty() => version,
        _ => package,
    }
}

/// Language identifier advertised to editors and WASM hosts.
///
/// Non-exhaustive (ADR 0015 §6): a new query language is a new variant and a
/// minor release, so a `match` outside this crate needs a wildcard arm.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
#[non_exhaustive]
pub enum LanguageId {
    #[serde(rename = "kql", alias = "opentide-kql")]
    Kql,
    #[serde(rename = "spl", alias = "opentide-spl")]
    Spl,
    #[serde(rename = "opentide-yaml", alias = "yaml", alias = "tide")]
    TideYaml,
    /// Elasticsearch ES|QL (Elastic Security `esql` rules).
    #[serde(rename = "esql", alias = "opentide-esql")]
    Esql,
    /// Elasticsearch Event Query Language (Elastic Security `eql` rules).
    #[serde(rename = "eql", alias = "opentide-eql")]
    Eql,
    /// Kibana Query Language. Kibana's API calls it `kuery`; `KQL` stays Kusto.
    #[serde(rename = "kuery", alias = "opentide-kuery")]
    Kuery,
    /// Lucene query string syntax (Elastic `language: lucene`).
    #[serde(rename = "lucene", alias = "opentide-lucene")]
    Lucene,
    /// A configuration TOML file under `.opentide/configurations/`. The host
    /// checks it (opentide's models); the engine places the findings. Not an
    /// alias of `toml`: only those files are this language.
    #[serde(rename = "opentide-config")]
    Config,
    /// Falco rule conditions (Sysdig Secure `configurations.sysdig`).
    #[serde(rename = "falco", alias = "opentide-falco")]
    Falco,
    /// CrowdStrike Query Language: Falcon LogScale and Next-Gen SIEM
    /// (`configurations.crowdstrike`). Not Cassandra's CQL.
    #[serde(rename = "cql", alias = "opentide-cql")]
    Cql,
    /// YARA signatures as YARA-X 1.x compiles them (yara-1.0; HarfangLab
    /// and Bitdefender `yara` blocks).
    #[serde(rename = "yara", alias = "opentide-yara")]
    Yara,
    /// The Exabeam Query Language of the New-Scale SIEM (exabeam-1.0;
    /// `configurations.exabeam`, `system: exabeam` hunts). Exabeam's guides
    /// call it "EQL"; opentide never does, because `eql` is Elastic's.
    #[serde(rename = "exabeam", alias = "opentide-exabeam")]
    Exabeam,
    /// YARA-L 2.0, the detection and search language of Google Security
    /// Operations (yara-l-1.0; `configurations.google_secops`, `.yaral` and
    /// `.yl2` files). Not YARA: no code is shared.
    #[serde(rename = "yaral", alias = "opentide-yaral", alias = "yara-l")]
    Yaral,
    /// The Datadog log search syntax (Datadog Cloud SIEM detection-rule
    /// queries, `.datadog` files): Datadog's API calls it `event_query`.
    #[serde(rename = "datadog", alias = "opentide-datadog")]
    Datadog,
    /// S1QL 2.0, the query language of SentinelOne (s1ql-1.0): the body of a
    /// STAR custom detection rule (`configurations.sentinel_one`, `.s1ql`
    /// files), and a hunt's `PowerQuery` pipeline. Not S1QL 1.0 (Deep
    /// Visibility).
    #[serde(rename = "s1ql", alias = "opentide-s1ql")]
    S1ql,
    /// Sigma: the generic detection rule format (Sigma specification 2.1.0:
    /// detection, correlation and filter documents), with a dialect per
    /// platform (`standard`, `harfanglab`). `.sigma` files; never `.yml` or
    /// `.yaml`, which are Tide's.
    #[serde(rename = "sigma", alias = "opentide-sigma")]
    Sigma,
    /// LEQL, the Log Entry Query Language of Rapid7 SIEM (leql-1.0): the
    /// custom detection rules of `configurations.rapid7` and `.leql` files.
    /// Not yet in [`Self::QUERY_LANGUAGES`]: its hosts are not wired.
    #[serde(rename = "leql", alias = "opentide-leql")]
    Leql,
}

impl LanguageId {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Kql => "kql",
            Self::Spl => "spl",
            Self::TideYaml => "opentide-yaml",
            Self::Esql => "esql",
            Self::Eql => "eql",
            Self::Kuery => "kuery",
            Self::Lucene => "lucene",
            Self::Config => "opentide-config",
            Self::Falco => "falco",
            Self::Cql => "cql",
            Self::Yara => "yara",
            Self::Exabeam => "exabeam",
            Self::Yaral => "yaral",
            Self::Datadog => "datadog",
            Self::S1ql => "s1ql",
            Self::Sigma => "sigma",
            Self::Leql => "leql",
        }
    }

    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "kql" | "opentide-kql" | "KQL" | "kusto" => Some(Self::Kql),
            "spl" | "opentide-spl" | "SPL" => Some(Self::Spl),
            "opentide-yaml" | "yaml" | "tide" | "tide-yaml" => Some(Self::TideYaml),
            "esql" | "opentide-esql" | "ES|QL" | "es|ql" | "ESQL" => Some(Self::Esql),
            "eql" | "opentide-eql" | "EQL" => Some(Self::Eql),
            "kuery" | "opentide-kuery" | "kibana-kql" => Some(Self::Kuery),
            "lucene" | "opentide-lucene" | "Lucene" => Some(Self::Lucene),
            "opentide-config" => Some(Self::Config),
            "falco" | "opentide-falco" | "Falco" => Some(Self::Falco),
            "cql" | "opentide-cql" | "CQL" | "logscale" | "crowdstrike" => Some(Self::Cql),
            "yara" | "opentide-yara" | "YARA" => Some(Self::Yara),
            "exabeam" | "opentide-exabeam" | "Exabeam" => Some(Self::Exabeam),
            "yaral" | "opentide-yaral" | "yara-l" | "YARA-L" => Some(Self::Yaral),
            "datadog" | "opentide-datadog" | "Datadog" => Some(Self::Datadog),
            "s1ql" | "opentide-s1ql" | "S1QL" => Some(Self::S1ql),
            "sigma" | "opentide-sigma" | "Sigma" => Some(Self::Sigma),
            "leql" | "opentide-leql" | "LEQL" => Some(Self::Leql),
            _ => None,
        }
    }

    /// Language of a raw query file, from its extension. Anything else is
    /// Tide YAML or unknown, which the caller decides.
    pub fn from_extension(extension: &str) -> Option<Self> {
        match extension {
            "kql" => Some(Self::Kql),
            "spl" => Some(Self::Spl),
            "esql" => Some(Self::Esql),
            "eql" => Some(Self::Eql),
            "kuery" => Some(Self::Kuery),
            "lucene" => Some(Self::Lucene),
            "falco" => Some(Self::Falco),
            "cql" => Some(Self::Cql),
            "yar" | "yara" => Some(Self::Yara),
            "exabeam" => Some(Self::Exabeam),
            "yaral" | "yl2" => Some(Self::Yaral),
            "datadog" => Some(Self::Datadog),
            "s1ql" => Some(Self::S1ql),
            "sigma" => Some(Self::Sigma),
            _ => None,
        }
    }

    /// Query languages with a grammar and an engine. A slice, not an array,
    /// so a new language does not change the constant's type.
    pub const QUERY_LANGUAGES: &'static [Self] = &[
        Self::Kql,
        Self::Spl,
        Self::Esql,
        Self::Eql,
        Self::Kuery,
        Self::Lucene,
        Self::Falco,
        Self::Cql,
        Self::Yara,
        Self::Exabeam,
        Self::Yaral,
        Self::Datadog,
        Self::S1ql,
        Self::Sigma,
    ];
}

impl fmt::Display for LanguageId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Zero-based UTF-16-friendly line/character position (LSP).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
pub struct Position {
    pub line: u32,
    pub character: u32,
}

impl Position {
    pub fn new(line: u32, character: u32) -> Self {
        Self { line, character }
    }
}

/// Half-open range in a document.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Range {
    pub start: Position,
    pub end: Position,
}

impl Range {
    pub fn new(start: Position, end: Position) -> Self {
        Self { start, end }
    }

    pub fn point(line: u32, character: u32) -> Self {
        let p = Position::new(line, character);
        Self { start: p, end: p }
    }

    pub fn contains(&self, position: Position) -> bool {
        (position.line > self.start.line
            || (position.line == self.start.line && position.character >= self.start.character))
            && (position.line < self.end.line
                || (position.line == self.end.line && position.character <= self.end.character))
    }
}

/// Byte span in the original source (UTF-8).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ByteSpan {
    pub start: usize,
    pub end: usize,
}

impl ByteSpan {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    pub fn is_empty(self) -> bool {
        self.start >= self.end
    }
}

/// The text of a document without its leading UTF-8 byte-order mark
/// (U+FEFF, `EF BB BF`), if it has one. Some Windows editors save files with
/// one; an editor neither shows it nor counts it as a column, so a document's
/// offsets and positions are those of the text after it.
pub fn strip_bom(text: &str) -> &str {
    text.strip_prefix('\u{feff}').unwrap_or(text)
}

/// [`strip_bom`], with `offset` (a byte offset into `text`) moved onto the
/// text it returns. An offset inside the mark is the start of the text.
/// Where the run of characters `keep` accepts that ends `text` starts: the
/// byte after the last character it rejects, or 0. Always a char boundary,
/// whatever the rejected character's width (#182: `rfind(...) + 1` landed
/// inside `é`).
pub fn word_start(text: &str, keep: impl Fn(char) -> bool) -> usize {
    text.char_indices()
        .rev()
        .find(|(_, c)| !keep(*c))
        .map_or(0, |(i, c)| i + c.len_utf8())
}

pub fn strip_bom_at(text: &str, offset: usize) -> (&str, usize) {
    let stripped = strip_bom(text);
    let shift = text.len() - stripped.len();
    (stripped, offset.saturating_sub(shift))
}

/// The plain structs the position converter's contracts read and build,
/// declared to Verus: public fields, read and built through them. Trusted:
/// docs/internal/proofs.md.
#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExPosition(Position);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExRange(Range);

#[cfg(verus_keep_ghost)]
#[verifier::external_type_specification]
pub struct ExByteSpan(ByteSpan);

/// The UTF-16 length of `c` ([`char::len_utf16`]).
#[verus_spec(n => ensures n == opentide_spec::char_utf16_len(c))]
pub(crate) fn char_len_utf16(c: char) -> usize {
    if (c as u32) < 0x1_0000 { 1 } else { 2 }
}

/// The UTF-8 length of `c` ([`char::len_utf8`]), as [`opentide_spec::char_utf8_len`].
#[verus_spec(n => ensures n == opentide_spec::char_utf8_len(c))]
pub(crate) fn char_len_utf8(c: char) -> usize {
    proof! {
        opentide_spec::lemma_encode_scalar(c);
    }
    c.len_utf8()
}

/// The byte length of `source`: [`opentide_spec::utf8_len`] of its chars.
#[verus_spec(n => ensures n == opentide_spec::utf8_len(source@), source.spec_bytes().len() == n)]
pub(crate) fn byte_len(source: &str) -> usize {
    proof! {
        opentide_spec::lemma_encode_utf8_len(source@);
    }
    let bytes = source.as_bytes();
    bytes.len()
}

/// The (line, UTF-16 column) of byte `offset` in `source`, by a scan from the
/// start: [`opentide_spec::pos_after`] the chars that end at or before `offset`
/// ([`opentide_spec::chars_within`]). A line ends at a `\n`, a `\r\n` or a lone
/// `\r` (LSP 3.17, #2849); an offset between the `\r` and the `\n` of a `\r\n`
/// reads as the end of its line. Never more lines than chars nor more columns
/// than bytes, so both fit a `u32` under the 4 GiB bound (#843).
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r =>
    ensures
        (r.0 as nat, r.1 as nat) == opentide_spec::pos_after(
            source@,
            opentide_spec::chars_within(source@, offset as nat) as int,
        ),
        r.0 <= source@.len(),
        r.1 <= opentide_spec::utf8_len(source@),
)]
fn scan_position(source: &str, offset: usize) -> (usize, usize) {
    proof_decl! { let ghost t = source@; }
    let mut line = 0usize;
    let mut character = 0usize;
    // The position before the last char, and whether that char is a `\r`.
    let mut before = (0usize, 0usize);
    let mut cr = false;
    let mut clamp = false;
    let mut idx = 0usize;
    let mut chars = source.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            0 <= i <= t.len(),
            idx == opentide_spec::utf8_len(t.take(i)),
            idx <= offset,
            (line as nat, character as nat) == opentide_spec::pos_of(t.take(i)),
            cr == (i > 0 && t[i - 1] == '\r'),
            i > 0 ==> (before.0 as nat, before.1 as nat) == opentide_spec::pos_of(t.take(i - 1)),
            before.0 <= i,
            before.1 <= idx,
            line <= i,
            line <= idx,
            character <= idx,
        invariant_except_break
            chars.remaining() == t.skip(i),
            !clamp,
        ensures
            i == t.len() || opentide_spec::utf8_len(t.take(i + 1)) > offset,
            clamp == opentide_spec::in_crlf(t, i),
        decreases t.len() - i,
    ))]
    loop {
        let Some(ch) = chars.next() else {
            break;
        };
        let w = char_len_utf8(ch);
        proof! {
            assert(ch == t[i]);
            opentide_spec::lemma_encode_utf8_take(t, i);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            assert(t.take(i + 1).last() == ch);
            opentide_spec::lemma_char_lengths(ch);
        }
        if w > offset - idx {
            clamp = cr && ch == '\n';
            break;
        }
        let here = (line, character);
        if ch == '\n' {
            if !cr {
                line += 1;
                character = 0;
            }
        } else if ch == '\r' {
            line += 1;
            character = 0;
        } else {
            character += char_len_utf16(ch);
            proof! {
                opentide_spec::lemma_char_lengths(ch);
            };
        }
        before = here;
        cr = ch == '\r';
        idx += w;
        proof! {
            let s = t.take(i + 1);
            if i > 0 {
                assert(s[s.len() - 2] == t[i - 1]);
            }
            i = i + 1;
        };
    }
    proof! {
        opentide_spec::lemma_chars_within_unique(t, offset as nat, i);
        opentide_spec::lemma_prefix_monotonic(t, i, t.len() as int);
        assert(t.take(t.len() as int) =~= t);
    }
    if clamp { before } else { (line, character) }
}

/// The byte offset of the LSP position `(line, character)` in `source`, by
/// a scan from the start: [`offset_at`], a char boundary.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r => ensures r == offset_at(source@, line as nat, character as nat))]
fn scan_offset(source: &str, line: u32, character: u32) -> usize {
    proof_decl! { let ghost t = source@; }
    let _len = byte_len(source);
    let mut l = 0usize;
    let mut col = 0usize;
    let mut cr = false;
    let mut idx = 0usize;
    let mut chars = source.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            _len == opentide_spec::utf8_len(t),
            idx == opentide_spec::utf8_len(t.take(i)),
            (l as nat, col as nat) == opentide_spec::pos_of(t.take(i)),
            cr == (i > 0 && t[i - 1] == '\r'),
            cr ==> !hits(t, line as nat, character as nat, i - 1),
            l <= i,
            l <= idx,
            col <= idx,
            first_hit(t, line as nat, character as nat, 0) == first_hit(
                t,
                line as nat,
                character as nat,
                i,
            ),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(ch) = chars.next() else {
            break;
        };
        proof! {
            assert(ch == t[i]);
            opentide_spec::lemma_encode_utf8_take(t, i);
            opentide_spec::lemma_prefix_monotonic(t, i + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            assert(t.take(i + 1).last() == ch);
            let s = t.take(i + 1);
            if i > 0 {
                assert(s[s.len() - 2] == t[i - 1]);
            }
        }
        if ch == '\n' && cr {
            // Inside a `\r\n`: the `\r` was a stop for this line or ended another.
            proof! {
                assert(opentide_spec::in_crlf(t, i));
                assert(!opentide_spec::in_crlf(t, i - 1));
                assert(!hits(t, line as nat, character as nat, i));
            };
        } else {
            if l == line as usize && (col >= character as usize || ch == '\n' || ch == '\r') {
                proof! {
                    assert(!opentide_spec::in_crlf(t, i));
                    assert(hits(t, line as nat, character as nat, i));
                    assert(first_hit(t, line as nat, character as nat, i) == i);
                    assert(first_hit(t, line as nat, character as nat, 0) == i);
                    assert(offset_at(t, line as nat, character as nat) == opentide_spec::utf8_len(t.take(i)));
                }
                return idx;
            }
            if ch == '\n' || ch == '\r' {
                l += 1;
                col = 0;
            } else {
                col += char_len_utf16(ch);
                proof! {
                    opentide_spec::lemma_char_lengths(ch);
                };
            }
            proof! {
                assert(!opentide_spec::in_crlf(t, i));
                assert(!hits(t, line as nat, character as nat, i));
            };
        }
        cr = ch == '\r';
        idx += char_len_utf8(ch);
        proof! {
            i = i + 1;
        };
    }
    proof! {
        assert(t.take(i) =~= t);
    }
    idx
}

/// The line starts and UTF-16 corrections of a text, owned: what
/// [`LineIndex`] and [`with_line_index`] search.
#[verus_verify]
struct LineTable {
    /// Each line's first byte.
    starts: Vec<usize>,
    /// Lines that are pure ASCII, where a column is a byte distance.
    ascii: Vec<bool>,
    /// For each line but the last, whether its break is a `\r\n` (two bytes)
    /// rather than a `\n` or a lone `\r` (one): where its content ends.
    crlf: Vec<bool>,
    /// Each non-ASCII character's byte offset and the running sum, up to and
    /// including it, of its UTF-8 length minus its UTF-16 length: a column
    /// is the byte distance less that sum over the characters before it, so
    /// a long non-ASCII line needs no scan.
    wide: Vec<(usize, usize)>,
    /// Each line's first char (ghost: the proofs read it).
    #[cfg(verus_keep_ghost_body)]
    line_chars: Ghost<Seq<int>>,
    /// Each non-ASCII char's index (ghost: the proofs read it).
    #[cfg(verus_keep_ghost_body)]
    wide_chars: Ghost<Seq<int>>,
}

#[verus_verify]
impl LineTable {
    /// The table of `source`, in one pass over its chars. `lines` is only a
    /// capacity for the per-line vectors (an upper bound of its lines, from
    /// [`LineTable::new`]), so that each is one allocation: any value builds
    /// the same table.
    #[verus_verify(rlimit(60))]
    #[expect(clippy::too_many_lines, reason = "the build loop carries its proof")]
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    #[verus_spec(r => ensures r.wf(source@))]
    fn build(source: &str, lines: usize) -> Self {
        proof_decl! { let ghost t = source@; }
        let _len = byte_len(source);
        // One allocation each for the per-line vectors; `wide` grows as
        // its characters come.
        let mut starts: Vec<usize> = Vec::with_capacity(lines);
        starts.push(0);
        let mut ascii: Vec<bool> = Vec::with_capacity(lines);
        let mut crlf: Vec<bool> = Vec::with_capacity(lines);
        let mut wide: Vec<(usize, usize)> = Vec::new();
        proof_decl! { let ghost mut ls: Seq<int> = seq![0]; }
        proof_decl! { let ghost mut wc: Seq<int> = seq![]; }
        let mut line_ascii = true;
        let mut cr = false;
        let mut idx = 0usize;
        let mut extra = 0usize;
        let mut chars = source.chars();
        proof_decl! { let ghost mut i: int = 0; }
        proof! {
            assert(t.take(0) =~= Seq::<char>::empty());
            assert(ascii_gap(t, wc, 0, 0));
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= i <= t.len(),
                chars.remaining() == t.skip(i),
                _len == opentide_spec::utf8_len(t),
                idx == opentide_spec::utf8_len(t.take(i)),
                idx <= _len,
                extra == excess(t.take(i)),
                extra <= idx,
                table_upto(t, i, ls, wc, starts@, ascii@, wide@, crlf@),
                ascii@.len() == ls.len() - 1,
                line_ascii == all_ascii(t, ls.last(), i),
                cr == (i > 0 && t[i - 1] == '\r'),
            ensures
                i == t.len(),
            decreases t.len() - i,
        ))]
        loop {
            let Some(ch) = chars.next() else {
                break;
            };
            let w = char_len_utf8(ch);
            proof! {
                assert(ch == t[i]);
                opentide_spec::lemma_encode_utf8_take(t, i);
                opentide_spec::lemma_prefix_monotonic(t, i + 1, t.len() as int);
                assert(t.take(t.len() as int) =~= t);
                assert(t.take(i + 1).drop_last() =~= t.take(i));
                assert(t.take(i + 1).last() == ch);
                opentide_spec::lemma_char_lengths(ch);
                lemma_break_ascii(ch);
            }
            if ch == '\n' && cr {
                // The `\n` of a `\r\n`: the empty line the `\r` opened starts after it.
                proof! {
                    lemma_build_crlf(t, i, ls, wc, starts@, ascii@, wide@, crlf@, (idx + w) as usize);
                    lemma_lines_crlf(t, ls, i);
                }
                let last = starts.len() - 1;
                starts.set(last, idx + w);
                let at = crlf.len() - 1;
                crlf.set(at, true);
                proof! {
                    ls = ls.update(ls.len() - 1, i + 1);
                }
                line_ascii = true;
            } else if ch == '\n' || ch == '\r' {
                proof! {
                    lemma_build_break(t, i, ls, wc, starts@, ascii@, wide@, crlf@, line_ascii, (idx + w) as usize);
                    ls = ls.push(i + 1);
                }
                ascii.push(line_ascii);
                starts.push(idx + w);
                crlf.push(false);
                line_ascii = true;
            } else if (ch as u32) >= 0x80 {
                let u = char_len_utf16(ch);
                extra += w - u;
                proof! {
                    lemma_build_wide(t, i, ls, wc, starts@, ascii@, wide@, crlf@, idx, extra);
                    wc = wc.push(i);
                }
                line_ascii = false;
                wide.push((idx, extra));
            } else {
                proof! {
                    lemma_build_ascii(t, i, ls, wc, starts@, ascii@, wide@, crlf@);
                };
            }
            cr = ch == '\r';
            idx += w;
            proof! {
                i = i + 1;
            };
        }
        proof_decl! { let ghost a0 = ascii@; }
        ascii.push(line_ascii);
        proof! {
            assert forall|j: int| 0 <= j < ascii@.len() implies #[trigger] ascii@[j] == all_ascii(
                t,
                ls[j],
                line_end(t, ls, t.len() as int, j),
            ) by {
                if j < a0.len() {
                    assert(ascii@[j] == a0[j]);
                }
            }
        }
        proof_with! { line_chars: Ghost(ls), wide_chars: Ghost(wc) }
        LineTable {
            starts,
            ascii,
            crlf,
            wide,
        }
    }
}

/// The scan for `(gl, character)` along the line of `source` from char `a`
/// (byte `start`) to char `le` (byte `end`), a byte loop over its chars'
/// lead bytes: the byte offset of [`first_hit`] from `a`.
#[verus_spec(r =>
    with
        Ghost(gl): Ghost<nat>,
        Ghost(a): Ghost<int>,
        Ghost(le): Ghost<int>
    requires
        0 <= a <= le <= source@.len(),
        start == opentide_spec::utf8_len(source@.take(a)),
        end == opentide_spec::utf8_len(source@.take(le)),
        no_break(source@, a, le),
        line_cols(source@, gl, a, le),
        le < source@.len() ==> hits(source@, gl, character as nat, le),
    ensures
        r == opentide_spec::utf8_len(source@.take(first_hit(source@, gl, character as nat, a))),
)]
fn scan_line(source: &str, character: u32, start: usize, end: usize) -> usize {
    proof_decl! { let ghost t = source@; }
    proof_decl! { let ghost gc = character as nat; }
    let _len = byte_len(source);
    proof_decl! { let ghost n = _len as int; }
    let bytes = source.as_bytes();
    let mut p = start;
    let mut col = 0usize;
    proof_decl! { let ghost mut j = a; }
    proof! {
        assert(t.subrange(a, a) =~= Seq::<char>::empty());
        opentide_spec::lemma_prefix_monotonic(t, le, t.len() as int);
        assert(t.take(t.len() as int) =~= t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            0 <= a <= j <= le,
            le <= t.len(),
            end == opentide_spec::utf8_len(t.take(le)),
            end <= n,
            n == opentide_spec::utf8_len(t),
            bytes@ == vstd::utf8::encode_utf8(t),
            bytes@.len() == n,
            p == opentide_spec::utf8_len(t.take(j)),
            col == opentide_spec::utf16_len(t.subrange(a, j)),
            col <= p,
            no_break(t, a, le),
            line_cols(t, gl, a, le),
            first_hit(t, gl, gc, a) == first_hit(t, gl, gc, j),
            gc == character as nat,
        decreases end - p,
    ))]
    while p < end {
        proof! {
            if j == le {
                assert(p == end);
            }
            assert(j < le);
        }
        if col >= character as usize {
            proof! {
                lemma_line_stop(t, gl, gc, a, le, j);
            }
            return p;
        }
        proof! {
            opentide_spec::lemma_lead_byte(t, j);
            opentide_spec::lemma_char_lengths(t[j]);
            lemma_line_step(t, gl, gc, a, le, j);
            opentide_spec::lemma_prefix_monotonic(t, j + 1, le);
        }
        let w = lead_len_exec(bytes[p]);
        col += if w == 4 { 2 } else { 1 };
        p += w;
        proof! {
            j = j + 1;
        };
    }
    proof! {
        if j < le {
            opentide_spec::lemma_prefix_strict(t, j, le);
        }
        if le == t.len() {
            assert(first_hit(t, gl, gc, j) == t.len());
        }
    }
    end
}

/// The bytes a UTF-8 lead byte says its char has ([`opentide_spec::lead_len`]).
#[verus_spec(n => ensures n == opentide_spec::lead_len(b))]
fn lead_len_exec(b: u8) -> usize {
    if b < 0x80 {
        1
    } else if b < 0xE0 {
        2
    } else if b < 0xF0 {
        3
    } else {
        4
    }
}

/// How many of `v`, ascending, are at most `x`: a binary search.
#[verus_spec(r =>
    requires
        forall|i: int, j: int| 0 <= i < j < v@.len() ==> #[trigger] v@[i] < #[trigger] v@[j],
    ensures
        r <= v@.len(),
        forall|i: int| 0 <= i < r ==> #[trigger] v@[i] <= x,
        forall|i: int| r <= i < v@.len() ==> #[trigger] v@[i] > x,
)]
fn count_at_most(v: &[usize], x: usize) -> usize {
    let mut lo = 0;
    let mut hi = v.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= lo <= hi <= v@.len(),
            forall|i: int, j: int| 0 <= i < j < v@.len() ==> #[trigger] v@[i] < #[trigger] v@[j],
            forall|i: int| 0 <= i < lo ==> #[trigger] v@[i] <= x,
            forall|i: int| hi <= i < v@.len() ==> #[trigger] v@[i] > x,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid] <= x {
            proof! {
                assert forall|i: int| 0 <= i < mid + 1 implies #[trigger] v@[i] <= x by {
                    if i < mid {
                        assert(v@[i] < v@[mid as int]);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof! {
                assert forall|i: int| mid <= i < v@.len() implies #[trigger] v@[i] > x by {
                    if i > mid {
                        assert(v@[mid as int] < v@[i]);
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// How many of `v`, ascending by their first, start before `x`: a binary
/// search.
#[verus_spec(r =>
    requires
        forall|i: int, j: int| 0 <= i < j < v@.len() ==> #[trigger] v@[i].0 < #[trigger] v@[j].0,
    ensures
        r <= v@.len(),
        forall|i: int| 0 <= i < r ==> #[trigger] v@[i].0 < x,
        forall|i: int| r <= i < v@.len() ==> #[trigger] v@[i].0 >= x,
)]
fn count_before(v: &[(usize, usize)], x: usize) -> usize {
    let mut lo = 0;
    let mut hi = v.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= lo <= hi <= v@.len(),
            forall|i: int, j: int| 0 <= i < j < v@.len() ==> #[trigger] v@[i].0 < #[trigger] v@[j].0,
            forall|i: int| 0 <= i < lo ==> #[trigger] v@[i].0 < x,
            forall|i: int| hi <= i < v@.len() ==> #[trigger] v@[i].0 >= x,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if v[mid].0 < x {
            proof! {
                assert forall|i: int| 0 <= i < mid + 1 implies #[trigger] v@[i].0 < x by {
                    if i < mid {
                        assert(v@[i].0 < v@[mid as int].0);
                    }
                }
            }
            lo = mid + 1;
        } else {
            proof! {
                assert forall|i: int| mid <= i < v@.len() implies #[trigger] v@[i].0 >= x by {
                    if i > mid {
                        assert(v@[mid as int].0 < v@[i].0);
                    }
                }
            }
            hi = mid;
        }
    }
    lo
}

/// The largest char boundary at or below `offset` in `source` (the length
/// past it): the byte offset of the chars `offset` covers whole.
#[verus_spec(r =>
    ensures
        r == opentide_spec::utf8_len(source@.take(opentide_spec::chars_within(source@, offset as nat) as int)),
)]
fn floor_char_boundary(source: &str, offset: usize) -> usize {
    proof_decl! { let ghost t = source@; }
    let n = byte_len(source);
    let bytes = source.as_bytes();
    proof! {
        opentide_spec::lemma_chars_within(t, offset as nat);
        assert(t.take(t.len() as int) =~= t);
    }
    if offset >= n {
        proof! {
            opentide_spec::lemma_chars_within_unique(t, offset as nat, t.len() as int);
        }
        return n;
    }
    proof_decl! { let ghost k = opentide_spec::chars_within(t, offset as nat) as int; }
    proof_decl! { let ghost f = opentide_spec::utf8_len(t.take(k)) as int; }
    proof! {
        if k == t.len() {
            assert(t.take(k) =~= t);
        }
        assert(k < t.len());
        opentide_spec::lemma_encode_utf8_take(t, k);
        opentide_spec::lemma_encode_scalar(t[k]);
        assert(bytes@ == vstd::utf8::encode_utf8(t));
        assert(!vstd::utf8::is_continuation_byte(bytes@[f]));
    }
    let mut i = offset;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            f <= i <= offset,
            offset < n,
            bytes@.len() == n,
            bytes@ == vstd::utf8::encode_utf8(t),
            !vstd::utf8::is_continuation_byte(bytes@[f]),
            f + opentide_spec::char_utf8_len(t[k]) > offset,
            k < t.len(),
            forall|j: int|
                0 <= j < opentide_spec::char_utf8_len(t[k]) ==> bytes@[f + j]
                    == #[trigger] vstd::utf8::encode_scalar(t[k] as u32)[j],
            forall|j: int|
                1 <= j < vstd::utf8::encode_scalar(t[k] as u32).len()
                    ==> vstd::utf8::is_continuation_byte(
                    #[trigger] vstd::utf8::encode_scalar(t[k] as u32)[j],
                ),
            vstd::utf8::encode_scalar(t[k] as u32).len() == opentide_spec::char_utf8_len(t[k]),
        decreases i,
    ))]
    while i > 0 && bytes[i] >= 0x80 && bytes[i] < 0xC0 {
        proof! { assert(i != f); }
        proof! { assert(bytes@[f + (i - f)] == vstd::utf8::encode_scalar(t[k] as u32)[i - f]); }
        i -= 1;
    }
    proof! {
        if i > f {
            assert(bytes@[f + (i - f)] == vstd::utf8::encode_scalar(t[k] as u32)[i - f]);
        }
    }
    i
}

#[verus_verify]
impl LineTable {
    /// The byte where line `line`'s content ends: where its line break starts,
    /// or the text's end for the last line.
    #[verus_spec(r =>
        with
            Ghost(t): Ghost<Seq<char>>
        requires
            self.wf(t),
            line < self.starts@.len(),
            n == opentide_spec::utf8_len(t),
        ensures
            r == opentide_spec::utf8_len(
                t.take(line_end(t, self.line_chars@, t.len() as int, line as int)),
            ),
    )]
    fn content_end(&self, line: usize, n: usize) -> usize {
        if line + 1 < self.starts.len() {
            proof! {
                self.lemma_break_bytes(t, line as int);
            }
            let blen = if self.crlf[line] { 2 } else { 1 };
            self.starts[line + 1] - blen
        } else {
            proof! {
                assert(t.take(t.len() as int) =~= t);
            }
            n
        }
    }

    /// The [`excess`] of the chars before byte offset `offset`, a char
    /// boundary: the running sum of the last non-ASCII char before it.
    #[verus_spec(r =>
        with
            Ghost(t): Ghost<Seq<char>>,
            Ghost(k): Ghost<int>
        requires
            self.wf(t),
            0 <= k <= t.len(),
            offset == opentide_spec::utf8_len(t.take(k)),
        ensures
            r == excess(t.take(k)),
    )]
    fn excess_before(&self, offset: usize) -> usize {
        proof_decl! { let ghost wc = self.wide_chars@; }
        proof! {
            assert forall|i: int, j: int| 0 <= i < j < self.wide@.len() implies #[trigger] self.wide@[i].0
                < #[trigger] self.wide@[j].0 by {
                assert(wc[i] < wc[j]);
                opentide_spec::lemma_prefix_strict(t, wc[i], wc[j]);
            }
        }
        let q = count_before(self.wide.as_slice(), offset);
        proof! {
            // q counts the non-ASCII chars before char k.
            if q > 0 {
                let w = wc[q - 1];
                assert(self.wide@[q - 1].0 < offset);
                if w >= k {
                    opentide_spec::lemma_prefix_monotonic(t, k, w);
                }
                assert(w < k);
            }
            if q < wc.len() {
                let w = wc[q as int];
                assert(self.wide@[q as int].0 >= offset);
                if w < k {
                    opentide_spec::lemma_prefix_strict(t, w, k);
                }
                assert(w >= k);
            }
            let a = if q == 0 {
                0
            } else {
                wc[q - 1] + 1
            };
            assert(ascii_gap(t, wc, q as int, t.len() as int));
            assert(all_ascii(t, a, k));
            lemma_excess_split(t, a, k);
            if q == 0 {
                assert(t.take(0) =~= Seq::<char>::empty());
            }
        }
        if q == 0 { 0 } else { self.wide[q - 1].1 }
    }

    /// The position of byte `offset` in `source`, the text the table was built
    /// from: [`scan_position`]'s, with a binary search for the line and
    /// one for the column's correction.
    #[verus_verify(rlimit(100))]
    #[verus_spec(r =>
        requires
            self.wf(source@),
        ensures
            (r.0 as nat, r.1 as nat) == opentide_spec::pos_after(
                source@,
                opentide_spec::chars_within(source@, offset as nat) as int,
            ),
            r.0 <= source@.len(),
            r.1 <= opentide_spec::utf8_len(source@),
    )]
    fn position_of(&self, source: &str, offset: usize) -> (usize, usize) {
        proof_decl! { let ghost t = source@; }
        proof_decl! { let ghost ls = self.line_chars@; }
        proof_decl! { let ghost k = opentide_spec::chars_within(t, offset as nat) as int; }
        proof! {
            opentide_spec::lemma_chars_within(t, offset as nat);
        }
        let offset = floor_char_boundary(source, offset);
        proof! {
            assert forall|i: int, j: int| 0 <= i < j < self.starts@.len() implies #[trigger] self.starts@[i]
                < #[trigger] self.starts@[j] by {
                assert(ls[i] < ls[j]);
                opentide_spec::lemma_prefix_strict(t, ls[i], ls[j]);
            }
        }
        let m = count_at_most(self.starts.as_slice(), offset);
        proof! {
            assert(self.starts@[0] == 0) by {
                assert(t.take(0) =~= Seq::<char>::empty());
            }
            assert(m >= 1);
        }
        let line = m - 1;
        let start = self.starts[line];
        let n = byte_len(source);
        proof_with! { Ghost(t) }
        let end = self.content_end(line, n);
        let off = if offset > end { end } else { offset };
        proof_decl! { let ghost l = line as int; }
        proof_decl! { let ghost le = line_end(t, ls, t.len() as int, l); }
        proof_decl! {
            let ghost kk = if k <= le {
                k
            } else {
                le
            };
        }
        proof! {
            assert(self.starts@[l] == opentide_spec::utf8_len(t.take(ls[l])));
            assert(self.starts@[l] <= offset);
            if ls[l] > k {
                opentide_spec::lemma_prefix_strict(t, k, ls[l]);
            }
            if l + 1 < ls.len() {
                assert(self.starts@[l + 1] == opentide_spec::utf8_len(t.take(ls[l + 1])));
                assert(self.starts@[l + 1] > offset);
                if ls[l + 1] <= k {
                    opentide_spec::lemma_prefix_monotonic(t, ls[l + 1], k);
                }
            }
            self.lemma_line_of(t, k, l);
            self.lemma_index_at_least(t, l);
            self.lemma_line_span(t, l, 0);
            // The offset is clamped to the line's content: `off` is char `kk`'s.
            if k <= le {
                opentide_spec::lemma_prefix_monotonic(t, k, le);
            } else {
                opentide_spec::lemma_prefix_strict(t, le, k);
            }
            assert(ls[l] <= kk <= le);
            opentide_spec::lemma_prefix_monotonic(t, kk, t.len() as int);
            opentide_spec::lemma_prefix_monotonic(t, ls[l], kk);
            assert(t.take(t.len() as int) =~= t);
            opentide_spec::lemma_utf16_split(t, ls[l], kk);
            lemma_excess_split(t, ls[l], kk);
            assert(all_ascii(t, ls[l], le) ==> all_ascii(t, ls[l], kk));
        }
        let character = if self.ascii[line] {
            off - start
        } else {
            proof_with! { Ghost(t), Ghost(kk) }
            let to = self.excess_before(off);
            proof_with! { Ghost(t), Ghost(ls[line as int]) }
            let from = self.excess_before(start);
            off - start - (to - from)
        };
        (line, character)
    }

    /// The byte offset of the LSP position `(line, character)` in `source`,
    /// the text the table was built from: [`scan_offset`]'s, from the line's
    /// start.
    #[verus_spec(r =>
        requires
            self.wf(source@),
        ensures
            r == offset_at(source@, line as nat, character as nat),
    )]
    fn offset_of(&self, source: &str, line: u32, character: u32) -> usize {
        proof_decl! { let ghost t = source@; }
        proof_decl! { let ghost ls = self.line_chars@; }
        let n = byte_len(source);
        let line = line as usize;
        if line >= self.starts.len() {
            proof! {
                let (gl, gc) = (line as nat, character as nat);
                assert forall|j: int| 0 <= j < t.len() implies !#[trigger] hits(t, gl, gc, j) by {
                    let l = self.find_line(t, j, ls.len() - 1);
                    self.lemma_line_of(t, j, l);
                }
                lemma_first_hit_from(t, gl, gc, 0, t.len() as int);
                assert(t.take(t.len() as int) =~= t);
            }
            return n;
        }
        let start = self.starts[line];
        proof! {
            self.lemma_line_span(t, line as int, character as nat);
            opentide_spec::lemma_prefix_monotonic(
                t,
                ls[line as int],
                line_end(t, ls, t.len() as int, line as int),
            );
            opentide_spec::lemma_prefix_monotonic(
                t,
                line_end(t, ls, t.len() as int, line as int),
                t.len() as int,
            );
            assert(t.take(t.len() as int) =~= t);
        }
        proof_with! { Ghost(t) }
        let end = self.content_end(line, n);
        if self.ascii[line] {
            proof! {
                lemma_ascii_line_hit(
                    t,
                    line as nat,
                    character as nat,
                    ls[line as int],
                    line_end(t, ls, t.len() as int, line as int),
                );
            }
            return start + core::cmp::min(character as usize, end - start);
        }
        proof_with! { Ghost(line as nat), Ghost(ls[line as int]), Ghost(line_end(t, ls, t.len() as int, line as int)) }
        scan_line(source, character, start, end)
    }
}

/// The code points of `line` that come before UTF-16 column `units`: the
/// fewest chars whose UTF-16 length reaches it, or all of them. A column
/// inside a char's two units counts that char.
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
#[verus_spec(r =>
    ensures
        r <= line@.len(),
        r < line@.len() ==> opentide_spec::utf16_len(line@.take(r as int)) >= units,
        r > 0 ==> opentide_spec::utf16_len(line@.take(r - 1)) < units,
)]
pub fn utf16_to_points(line: &str, units: u32) -> usize {
    proof_decl! { let ghost t = line@; }
    let _len = byte_len(line);
    let mut chars = line.chars();
    let mut acc = 0usize;
    let mut points = 0usize;
    proof! {
        assert(t.take(0) =~= Seq::<char>::empty());
        opentide_spec::lemma_lengths_bounded(t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            t == line@,
            _len == opentide_spec::utf8_len(t),
            t.len() <= _len,
            points <= t.len(),
            chars.remaining() == t.skip(points as int),
            acc == opentide_spec::utf16_len(t.take(points as int)),
            points > 0 ==> opentide_spec::utf16_len(t.take(points - 1)) < units,
        ensures
            points <= t.len(),
            points < t.len() ==> acc >= units,
            acc == opentide_spec::utf16_len(t.take(points as int)),
            points > 0 ==> opentide_spec::utf16_len(t.take(points - 1)) < units,
        decreases t.len() - points,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        if acc >= units as usize {
            break;
        }
        proof! {
            assert(c == t[points as int]);
            assert(t.take(points + 1).drop_last() =~= t.take(points as int));
            assert(t.take(points + 1).last() == c);
            opentide_spec::lemma_lengths_bounded(t.take(points + 1));
            opentide_spec::lemma_prefix_monotonic(t, points + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
        }
        acc += char_len_utf16(c);
        points += 1;
    }
    points
}

/// The byte offset in `line` of its char `n`, or of its end when it has
/// no char `n`: a char boundary.
#[verus_spec(r =>
    ensures
        r == opentide_spec::utf8_len(
            line@.take(
                if n < line@.len() {
                    n as int
                } else {
                    line@.len() as int
                },
            ),
        ),
        opentide_spec::char_boundary(line@, r as nat),
)]
pub fn char_offset(line: &str, n: usize) -> usize {
    proof_decl! { let ghost t = line@; }
    let _len = byte_len(line);
    let mut chars = line.chars();
    let mut at = 0usize;
    let mut k = 0usize;
    proof! {
        assert(t.take(0) =~= Seq::<char>::empty());
        assert(t.take(t.len() as int) =~= t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            t == line@,
            _len == opentide_spec::utf8_len(t),
            k <= n,
            k <= t.len(),
            chars.remaining() == t.skip(k as int),
            at == opentide_spec::utf8_len(t.take(k as int)),
        ensures
            k <= t.len(),
            k <= n,
            k == n || k == t.len(),
            at == opentide_spec::utf8_len(t.take(k as int)),
        decreases n - k,
    ))]
    while k < n {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[k as int]);
            assert(t.take(k + 1).drop_last() =~= t.take(k as int));
            assert(t.take(k + 1).last() == c);
            opentide_spec::lemma_prefix_monotonic(t, k + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
        }
        at += char_len_utf8(c);
        k += 1;
    }
    proof! {
        opentide_spec::lemma_prefix_boundary(t, k as int);
    }
    at
}

/// The UTF-16 length of the first `column` chars of `line`, or of all of
/// them: an LSP column from a code-point one.
#[verus_spec(r =>
    ensures
        r == opentide_spec::utf16_len(
            line@.take(
                if column < line@.len() {
                    column as int
                } else {
                    line@.len() as int
                },
            ),
        ),
)]
pub fn utf16_prefix(line: &str, column: usize) -> usize {
    proof_decl! { let ghost t = line@; }
    let _len = byte_len(line);
    let mut chars = line.chars();
    let mut units = 0usize;
    let mut k = 0usize;
    proof! {
        assert(t.take(0) =~= Seq::<char>::empty());
        assert(t.take(t.len() as int) =~= t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant_except_break
            t == line@,
            _len == opentide_spec::utf8_len(t),
            k <= column,
            k <= t.len(),
            chars.remaining() == t.skip(k as int),
            units == opentide_spec::utf16_len(t.take(k as int)),
        ensures
            k <= t.len(),
            k <= column,
            k == column || k == t.len(),
            units == opentide_spec::utf16_len(t.take(k as int)),
        decreases column - k,
    ))]
    while k < column {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[k as int]);
            assert(t.take(k + 1).drop_last() =~= t.take(k as int));
            assert(t.take(k + 1).last() == c);
            opentide_spec::lemma_lengths_bounded(t.take(k + 1));
            opentide_spec::lemma_prefix_monotonic(t, k + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
            assert(units + opentide_spec::char_utf16_len(c) <= _len);
        }
        units += char_len_utf16(c);
        k += 1;
    }
    units
}

/// A range that marks at least one character: `end` as it is when it comes
/// after `start`, else one column after `start` on its line.
#[verus_spec(r =>
    ensures
        r.0 == line && r.1 == column,
        after(end_line as nat, end_column as nat, line as nat, column as nat) ==> (r.2 == end_line
            && r.3 == end_column),
        column < usize::MAX ==> after(r.2 as nat, r.3 as nat, line as nat, column as nat),
)]
pub fn nonempty_range(
    line: usize,
    column: usize,
    end_line: usize,
    end_column: usize,
) -> (usize, usize, usize, usize) {
    if end_line < line || (end_line == line && end_column <= column) {
        (line, column, line, column.saturating_add(1))
    } else {
        (line, column, end_line, end_column)
    }
}

/// The end of a span on the line of its last character: an end at column 1
/// of a line after the start holds none of that line, so it moves to the
/// line before, after its last character (`last_length` chars, `None` when
/// that line is not in the text). It never moves before the start.
#[verus_spec(r =>
    ensures
        r.0 <= end_line,
        after(end_line as nat, end_column as nat, line as nat, column as nat) && column < usize::MAX
            ==> after(r.0 as nat, r.1 as nat, line as nat, column as nat),
        end_column != 1 || end_line <= line ==> r == (end_line, end_column),
        // After the last character of the line before, or past the start on the start's line.
        end_column == 1 && end_line > line && end_line >= 2 && last_length is Some ==> r.0
            == end_line - 1 && r.1 == past_column(
            if end_line - 1 == line && column > last_length->Some_0 {
                column
            } else {
                last_length->Some_0
            },
        ),
        // No line before, or not in the text: one character on the start's line, else the end.
        end_column == 1 && end_line > line && (end_line == 1 || last_length is None) ==> r == if end_line
            - 1 == line {
            (line, past_column(column))
        } else {
            (end_line, end_column)
        },
)]
pub fn end_on_last_line(
    line: usize,
    column: usize,
    end_line: usize,
    end_column: usize,
    last_length: Option<usize>,
) -> (usize, usize) {
    if end_column != 1 || end_line <= line {
        return (end_line, end_column);
    }
    let last = end_line - 1;
    match last_length {
        Some(length) if last > 0 => {
            if last == line {
                let at = length.saturating_add(1);
                let past = column.saturating_add(1);
                (last, std::cmp::max(at, past))
            } else {
                (last, length.saturating_add(1))
            }
        }
        _ => {
            if last == line {
                (line, column.saturating_add(1))
            } else {
                (end_line, end_column)
            }
        }
    }
}

/// The UTF-16 column of the code-point column `column` of `line`, within
/// the line.
#[verus_spec(r =>
    ensures
        r == column16(line@, column as nat),
        r <= opentide_spec::utf16_len(line@),
)]
fn column_in(line: &str, column: usize) -> usize {
    let r = utf16_prefix(line, column);
    proof! {
        let t = line@;
        let k = if column < t.len() { column as int } else { t.len() as int };
        opentide_spec::lemma_prefix_monotonic(t, k, t.len() as int);
        assert(t.take(t.len() as int) =~= t);
    }
    r
}

/// The UTF-16 length of the whole `line`.
#[verus_spec(r => ensures r == opentide_spec::utf16_len(line@))]
fn utf16_whole(line: &str) -> usize {
    let n = byte_len(line);
    proof! {
        opentide_spec::lemma_lengths_bounded(line@);
    }
    let r = utf16_prefix(line, n);
    proof! {
        assert(line@.take(line@.len() as int) =~= line@);
    }
    r
}

/// The 0-based LSP range `(start_line, start, end_line, end)` of a finding
/// in a text of `lines` (split at `\n`, a trailing `\r` already removed,
/// never empty), from its 1-based `line` (at least 1) and code-point
/// `column`s, `end_column` exclusive. Every position lies in the text, and
/// the start is not after the end:
///
/// - a line past the last is the end of the last line (a loader reports an
///   error at the end of its input as the line after it);
/// - a position on a line of the text is its column clamped to the line's
///   end, unchanged when already inside it;
/// - an end before the start's line is the start's line; an end with no
///   column is the start (a finding with a column), or the end of its line;
/// - on one line the end is at least the start.
///
/// Line breaks are the caller's: it splits at `\n` (`\r\n` too, a lone
/// `\r` does not break a line: LSP's does, tracked in #2849), so the contract
/// is over the lines it hands over.
#[expect(
    clippy::manual_unwrap_or,
    reason = "Verus has no specification of Option::unwrap_or: the match is what it reads"
)]
#[verus_spec(r =>
    requires
        lines.len() >= 1,
        line >= 1,
    ensures
        r.0 < lines.len() && r.2 < lines.len(),
        r.1 <= opentide_spec::utf16_len(lines@[r.0 as int]@),
        r.3 <= opentide_spec::utf16_len(lines@[r.2 as int]@),
        r.0 < r.2 || (r.0 == r.2 && r.1 <= r.3),
        line > lines.len() ==> r.0 == lines.len() - 1 && r.1 == opentide_spec::utf16_len(
            lines@[lines.len() - 1]@,
        ),
        line <= lines.len() && column is Some ==> r.0 == line - 1 && r.1 == column16(
            lines@[line - 1]@,
            zero_based(column->Some_0),
        ),
        line <= lines.len() && column is None ==> r.0 == line - 1 && r.1 == column16(
            lines@[line - 1]@,
            0,
        ),
        end_line is Some && end_line->Some_0 > lines.len() ==> r.2 == lines.len() - 1 && r.3
            == opentide_spec::utf16_len(lines@[lines.len() - 1]@),
        ({
            // The start's line, and the end's: never before it.
            let from = if line > lines.len() {
                lines.len()
            } else {
                line
            };
            let to = if end_line is Some && end_line->Some_0 > from {
                end_line->Some_0
            } else {
                from
            };
            let at = match end_column {
                Some(c) => column16(lines@[to - 1]@, zero_based(c)),
                None => if column is Some && to == from {
                    r.1 as nat
                } else {
                    opentide_spec::utf16_len(lines@[to - 1]@)
                },
            };
            to <= lines.len() ==> r.2 == to - 1 && r.3 == if to == from && at < r.1 {
                r.1 as nat
            } else {
                at
            }
        }),
)]
pub fn clamp_finding_range(
    lines: &[&str],
    line: usize,
    column: Option<usize>,
    end_line: Option<usize>,
    end_column: Option<usize>,
) -> (usize, usize, usize, usize) {
    let last = lines.len();
    let past = line > last;
    let line = if past { last } else { line };
    let start_text = lines[line - 1];
    let start = if past {
        utf16_whole(start_text)
    } else {
        let c = match column {
            Some(c) => c,
            None => 1,
        };
        let m = if c > 0 { c - 1 } else { 0 };
        column_in(start_text, m)
    };
    let named_end = match end_line {
        Some(e) => std::cmp::max(e, line),
        None => line,
    };
    let end_past = named_end > last;
    let end_line_at = if end_past { last } else { named_end };
    let end_text = lines[end_line_at - 1];
    let end = if end_past {
        utf16_whole(end_text)
    } else {
        match end_column {
            Some(c) => column_in(end_text, if c > 0 { c - 1 } else { 0 }),
            None => {
                if column.is_some() && end_line_at == line {
                    start
                } else {
                    utf16_whole(end_text)
                }
            }
        }
    };
    let end = if end_line_at == line {
        std::cmp::max(end, start)
    } else {
        end
    };
    (line - 1, start, end_line_at - 1, end)
}

/// The chars of `source` from char `a` (byte `start`) to char `b` (byte
/// `end`), counted over their lead bytes.
#[verus_spec(r =>
    with
        Ghost(a): Ghost<int>,
        Ghost(b): Ghost<int>
    requires
        0 <= a <= b <= source@.len(),
        start == opentide_spec::utf8_len(source@.take(a)),
        end == opentide_spec::utf8_len(source@.take(b)),
    ensures
        r == b - a,
)]
fn count_chars(source: &str, start: usize, end: usize) -> usize {
    proof_decl! { let ghost t = source@; }
    let _len = byte_len(source);
    let bytes = source.as_bytes();
    let mut p = start;
    let mut n = 0usize;
    proof_decl! { let ghost mut j = a; }
    proof! {
        opentide_spec::lemma_prefix_monotonic(t, b, t.len() as int);
        assert(t.take(t.len() as int) =~= t);
        opentide_spec::lemma_lengths_bounded(t);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == source@,
            0 <= a <= j <= b,
            b <= t.len(),
            t.len() <= _len,
            end == opentide_spec::utf8_len(t.take(b)),
            end <= _len,
            _len == opentide_spec::utf8_len(t),
            bytes@ == vstd::utf8::encode_utf8(t),
            bytes@.len() == _len,
            p == opentide_spec::utf8_len(t.take(j)),
            n == j - a,
        decreases end - p,
    ))]
    while p < end {
        proof! {
            if j == b {
                assert(p == end);
            }
            assert(j < b);
            opentide_spec::lemma_lead_byte(t, j);
            opentide_spec::lemma_prefix_monotonic(t, j + 1, b);
        }
        let w = lead_len_exec(bytes[p]);
        p += w;
        n += 1;
        proof! {
            j = j + 1;
        };
    }
    proof! {
        if j < b {
            opentide_spec::lemma_prefix_strict(t, j, b);
        }
    }
    n
}

/// The line starts of a text, in bytes and in chars: the char index, line
/// and code-point column of a byte offset by a binary search
/// (opentide-schema's `deployment.toml` diagnostics). Lines end at `\n`,
/// `\r\n` or a lone `\r`, as every converter reads them (#2849).
#[verus_verify]
pub struct CharLines {
    /// Each line's first byte.
    starts: Vec<usize>,
    /// Each line's first char.
    chars: Vec<usize>,
    /// For each line but the last, whether its break is a `\r\n`.
    crlf: Vec<bool>,
    /// `chars`, as the proofs read it.
    #[cfg(verus_keep_ghost_body)]
    line_chars: Ghost<Seq<int>>,
}

#[verus_verify]
impl CharLines {
    /// The line starts of `source`, in one pass over its chars.
    #[must_use]
    #[expect(clippy::too_many_lines, reason = "the build loop carries its proof")]
    #[expect(
        clippy::while_let_loop,
        reason = "Verus has no `while let`: the loop carries its invariants"
    )]
    #[verus_spec(r => ensures r.wf(source@))]
    pub fn new(source: &str) -> Self {
        proof_decl! { let ghost t = source@; }
        let _len = byte_len(source);
        let mut starts: Vec<usize> = Vec::new();
        starts.push(0);
        let mut chars: Vec<usize> = Vec::new();
        chars.push(0);
        let mut crlf: Vec<bool> = Vec::new();
        proof_decl! { let ghost mut ls: Seq<int> = seq![0]; }
        let mut idx = 0usize;
        let mut count = 0usize;
        let mut cr = false;
        let mut it = source.chars();
        proof! {
            assert(t.take(0) =~= Seq::<char>::empty());
            opentide_spec::lemma_lengths_bounded(t);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                t == source@,
                count <= t.len(),
                t.len() <= _len,
                it.remaining() == t.skip(count as int),
                _len == opentide_spec::utf8_len(t),
                idx == opentide_spec::utf8_len(t.take(count as int)),
                idx <= _len,
                lines_wf(t, ls, count as int),
                crlf_ok(t, ls, count as int, crlf@),
                cr == (count > 0 && t[count as int - 1] == '\r'),
                starts@.len() == ls.len(),
                chars@.len() == ls.len(),
                forall|j: int|
                    0 <= j < ls.len() ==> #[trigger] starts@[j] == opentide_spec::utf8_len(
                        t.take(ls[j]),
                    ),
                forall|j: int| 0 <= j < ls.len() ==> #[trigger] chars@[j] as int == ls[j],
            ensures
                count == t.len(),
            decreases t.len() - count,
        ))]
        loop {
            let Some(ch) = it.next() else {
                break;
            };
            let w = char_len_utf8(ch);
            proof! {
                assert(ch == t[count as int]);
                opentide_spec::lemma_prefix_monotonic(t, count + 1, t.len() as int);
                assert(t.take(t.len() as int) =~= t);
                assert(t.take(count + 1).drop_last() =~= t.take(count as int));
                assert(t.take(count + 1).last() == ch);
                opentide_spec::lemma_char_lengths(ch);
            }
            if ch == '\n' && cr {
                proof_decl! { let ghost before_starts = starts@; }
                proof_decl! { let ghost before_chars = chars@; }
                proof! {
                    lemma_lines_crlf(t, ls, count as int);
                    lemma_crlf_crlf(t, ls, count as int, crlf@);
                }
                let last = starts.len() - 1;
                starts.set(last, idx + w);
                chars.set(last, count + 1);
                let at = crlf.len() - 1;
                crlf.set(at, true);
                proof! {
                    let ls2 = ls.update(ls.len() - 1, count + 1);
                    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] starts@[j]
                        == opentide_spec::utf8_len(t.take(ls2[j])) by {
                        if j < ls.len() - 1 {
                            assert(starts@[j] == before_starts[j]);
                        }
                    }
                    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] chars@[j] as int
                        == ls2[j] by {
                        if j < ls.len() - 1 {
                            assert(chars@[j] == before_chars[j]);
                        }
                    }
                    ls = ls2;
                };
            } else if ch == '\n' || ch == '\r' {
                proof_decl! { let ghost before_starts = starts@; }
                proof_decl! { let ghost before_chars = chars@; }
                proof_decl! { let ghost before_crlf = crlf@; }
                starts.push(idx + w);
                chars.push(count + 1);
                crlf.push(false);
                proof! {
                    lemma_lines_break(t, ls, count as int);
                    lemma_crlf_break(t, ls, count as int, before_crlf);
                    let ls2 = ls.push(count + 1);
                    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] starts@[j]
                        == opentide_spec::utf8_len(t.take(ls2[j])) by {
                        if j < ls.len() {
                            assert(starts@[j] == before_starts[j]);
                            assert(ls2[j] == ls[j]);
                        }
                    }
                    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] chars@[j] as int
                        == ls2[j] by {
                        if j < ls.len() {
                            assert(chars@[j] == before_chars[j]);
                            assert(ls2[j] == ls[j]);
                        }
                    }
                    ls = ls2;
                };
            } else {
                proof! {
                    lemma_lines_extend(t, ls, count as int);
                    lemma_crlf_extend(t, ls, count as int, crlf@);
                };
            }
            cr = ch == '\r';
            idx += w;
            count += 1;
        }
        proof_with! { line_chars: Ghost(ls) }
        CharLines {
            starts,
            chars,
            crlf,
        }
    }

    /// The first byte of 0-based line `line`, or 0 past the last line.
    ///
    /// Proved: for the text the table was built from, the byte of the char
    /// index at position (`line`, 0) (`line_starts_at`) when the text has that
    /// line, else 0.
    #[must_use]
    #[verus_spec(r =>
        ensures
            forall|t: Seq<char>| #[trigger]
                self.wf(t) ==> if line <= opentide_spec::pos_after(t, t.len() as int).0 {
                    line_starts_at(t, line as nat, r as nat)
                } else {
                    r == 0
                },
    )]
    pub fn line_start_byte(&self, line: usize) -> usize {
        proof! {
            assert forall|t: Seq<char>| #[trigger] self.wf(t) implies if line
                <= opentide_spec::pos_after(t, t.len() as int).0 {
                line < self.starts@.len() && line_starts_at(t, line as nat, self.starts@[line as int] as nat)
            } else {
                line >= self.starts@.len()
            } by {
                let ls = self.line_chars@;
                lemma_lines_pos(t, ls, t.len() as int, ls.len() - 1);
                if line < ls.len() {
                    lemma_lines_start(t, ls, line as int);
                    assert(self.starts@[line as int] == opentide_spec::utf8_len(t.take(ls[line as int])));
                }
            }
        }
        if line < self.starts.len() {
            self.starts[line]
        } else {
            0
        }
    }

    /// The byte where line `line`'s content ends: where its line break
    /// starts, or the text's end for the last line.
    #[verus_spec(r =>
        with
            Ghost(t): Ghost<Seq<char>>
        requires
            self.wf(t),
            line < self.starts@.len(),
            n == opentide_spec::utf8_len(t),
        ensures
            r == opentide_spec::utf8_len(
                t.take(line_end(t, self.line_chars@, t.len() as int, line as int)),
            ),
    )]
    fn content_end(&self, line: usize, n: usize) -> usize {
        proof_decl! { let ghost ls = self.line_chars@; }
        if line + 1 < self.starts.len() {
            proof! {
                let l = line as int;
                let le = line_end(t, ls, t.len() as int, l);
                let p = ls[l + 1];
                assert(opentide_spec::ends_break(t, p - 1, t.len() as int));
                assert(ls[l] < p);
                assert(self.crlf@[l] == (p - le == 2));
                opentide_spec::lemma_lead_byte(t, le);
                lemma_break_ascii(t[le]);
                if le == p - 2 {
                    opentide_spec::lemma_lead_byte(t, le + 1);
                    lemma_break_ascii(t[le + 1]);
                }
            }
            let blen = if self.crlf[line] { 2 } else { 1 };
            self.starts[line + 1] - blen
        } else {
            proof! {
                assert(t.take(t.len() as int) =~= t);
            }
            n
        }
    }

    /// The mark of byte `offset` in `source`, the text the table was built
    /// from, floored to a char boundary: its char index, its line and its
    /// code-point column, both from 0. Between the `\r` and the `\n` of a
    /// `\r\n` (no position) the column is that of the `\r`.
    #[verus_spec(r =>
        requires
            self.wf(source@),
        ensures
            r.0 == opentide_spec::chars_within(source@, offset as nat),
            r.1 == opentide_spec::pos_after(source@, r.0 as int).0,
            r.2 == clamped(source@, r.0 as int) - line_start(
                source@.take(clamped(source@, r.0 as int)),
            ),
    )]
    pub fn mark(&self, source: &str, offset: usize) -> (usize, usize, usize) {
        proof_decl! { let ghost t = source@; }
        proof_decl! { let ghost ls = self.line_chars@; }
        proof_decl! { let ghost k = opentide_spec::chars_within(t, offset as nat) as int; }
        let len = byte_len(source);
        proof! {
            opentide_spec::lemma_chars_within(t, offset as nat);
            opentide_spec::lemma_lengths_bounded(t);
        }
        let offset = floor_char_boundary(source, offset);
        proof! {
            assert forall|i: int, j: int| 0 <= i < j < self.starts@.len() implies #[trigger] self.starts@[i]
                < #[trigger] self.starts@[j] by {
                assert(ls[i] < ls[j]);
                opentide_spec::lemma_prefix_strict(t, ls[i], ls[j]);
            }
        }
        let m = count_at_most(self.starts.as_slice(), offset);
        proof! {
            assert(self.starts@[0] == 0) by {
                assert(t.take(0) =~= Seq::<char>::empty());
            }
            assert(m >= 1);
        }
        let line = m - 1;
        let start = self.starts[line];
        let first = self.chars[line];
        proof_with! { Ghost(t) }
        let end = self.content_end(line, len);
        proof_decl! { let ghost l = line as int; }
        proof_decl! { let ghost le = line_end(t, ls, t.len() as int, l); }
        proof! {
            assert(self.starts@[l] == opentide_spec::utf8_len(t.take(ls[l])));
            assert(self.starts@[l] <= offset);
            if ls[l] > k {
                opentide_spec::lemma_prefix_strict(t, k, ls[l]);
            }
            if l + 1 < ls.len() {
                assert(self.starts@[l + 1] == opentide_spec::utf8_len(t.take(ls[l + 1])));
                assert(self.starts@[l + 1] > offset);
                if ls[l + 1] <= k {
                    opentide_spec::lemma_prefix_monotonic(t, ls[l + 1], k);
                }
            }
            assert(first as int == ls[l]);
            lemma_lines_start(t, ls, l);
            lemma_lines_pos(t, ls, k, l);
            assert(ls[l] <= le);
            assert(no_break(t, ls[l], le));
            // `offset` is past the line's content only between a `\r` and its `\n`.
            if k <= le {
                opentide_spec::lemma_prefix_monotonic(t, k, le);
                assert(!opentide_spec::in_crlf(t, k)) by {
                    if opentide_spec::in_crlf(t, k) {
                        if k > ls[l] {
                            assert(!opentide_spec::is_break_char(t[k - 1]));
                        }
                    }
                }
                assert(no_break(t, ls[l], k));
                lemma_line_start_along(t, ls[l], k);
            } else {
                opentide_spec::lemma_prefix_strict(t, le, k);
                assert(no_break(t, ls[l], le));
                lemma_line_start_along(t, ls[l], le);
            }
        }
        proof_with! { Ghost(ls[line as int]), Ghost(k) }
        let before = count_chars(source, start, offset);
        let col = if offset > end {
            proof! {
                assert(k > le);
                assert(k > ls[l]) by {
                    assert(le >= ls[l]);
                }
            }
            before - 1
        } else {
            before
        };
        (first + before, line, col)
    }
}

/// Convert a UTF-8 byte offset to an LSP position. An offset inside a
/// multi-byte character counts from that character's start: a span that ends
/// mid-character gives a slightly short range, never a panic.
///
/// Proved (`scan_position`, and `LineTable` when a table is installed):
/// for a text within the 4 GiB bound the position is `position_placed`:
/// `opentide_spec::pos_after` the chars that end at or before `offset`
/// (`opentide_spec::chars_within`), whose line and column fit a `u32` (#843).
/// The installed table's answer is `scoped::position`'s contract (trusted).
#[expect(
    clippy::cast_possible_truncation,
    reason = "LSP positions are u32 (lines, UTF-16 units); a document past 4 GiB is out of scope (#843)"
)]
#[verus_spec(r =>
    ensures
        opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> position_placed(
            source@,
            offset as nat,
            r,
        ),
)]
pub fn offset_to_position(source: &str, offset: usize) -> Position {
    match scoped::position(source, offset) {
        Some(position) => position,
        None => {
            let (line, character) = scan_position(source, offset);
            proof! {
                opentide_spec::lemma_lengths_bounded(source@);
            }
            Position {
                line: line as u32,
                character: character as u32,
            }
        }
    }
}

/// The LSP range of `span` in `source`. Each call scans `source` from its
/// start, unless [`with_line_index`] has installed the line table of this very
/// `source`: an engine that reports many findings runs its analysis inside
/// [`with_line_index`], so that converting them all stays linear.
///
/// Proved: for a text within the 4 GiB bound, each end is `position_placed`.
#[verus_spec(r =>
    ensures
        opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> {
            &&& position_placed(source@, span.start as nat, r.start)
            &&& position_placed(source@, span.end as nat, r.end)
        },
)]
pub fn span_to_range(source: &str, span: ByteSpan) -> Range {
    Range {
        start: offset_to_position(source, span.start),
        end: offset_to_position(source, span.end),
    }
}

/// Line starts of a text, for many offset-to-position conversions: each is a
/// binary search instead of [`offset_to_position`]'s scan from the start, so
/// converting every token of a large query stays linear.
///
/// Its table is the text's, whatever the text (`LineTable::wf`, the type's
/// invariant), as `LineIndex::from_hint`, the only constructor, proves.
#[verus_verify]
pub struct LineIndex<'a> {
    source: &'a str,
    table: LineTable,
}

#[verus_verify]
impl<'a> LineIndex<'a> {
    /// The index of `source`; `lines` is only a capacity hint for the table's
    /// per-line vectors (`LineTable::build`): any value builds the same table.
    #[verus_spec(r => ensures r.text() == source@)]
    fn from_hint(source: &'a str, lines: usize) -> Self {
        let table = LineTable::build(source, lines);
        LineIndex { source, table }
    }

    /// The position of byte `offset`: [`offset_to_position`]'s result, by
    /// binary search (`LineTable::position_of`).
    ///
    /// Proved: for a text within the 4 GiB bound, `position_placed`.
    #[expect(
        clippy::cast_possible_truncation,
        reason = "LSP positions are u32 (lines, UTF-16 units); a document past 4 GiB is out of scope (#843)"
    )]
    #[verus_spec(r =>
        ensures
            opentide_spec::text_within_bound(opentide_spec::utf8_len(self.text())) ==> position_placed(
                self.text(),
                offset as nat,
                r,
            ),
    )]
    pub fn position(&self, offset: usize) -> Position {
        proof! {
            use_type_invariant(self);
            opentide_spec::lemma_lengths_bounded(self.source@);
        }
        let (line, character) = self.table.position_of(self.source, offset);
        Position {
            line: line as u32,
            character: character as u32,
        }
    }

    /// Same result as [`span_to_range`]: each end is [`LineIndex::position`]'s.
    #[verus_spec(r =>
        ensures
            opentide_spec::text_within_bound(opentide_spec::utf8_len(self.text())) ==> {
                &&& position_placed(self.text(), span.start as nat, r.start)
                &&& position_placed(self.text(), span.end as nat, r.end)
            },
    )]
    pub fn range(&self, span: ByteSpan) -> Range {
        Range {
            start: self.position(span.start),
            end: self.position(span.end),
        }
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether char `j` of `t` is where [`position_to_offset`]'s scan stops for
/// `(line, col)`: on that line, at or past the column, or at the line's end
/// (a char of its line break).
pub open spec fn hits(t: Seq<char>, line: nat, col: nat, j: int) -> bool {
    &&& opentide_spec::pos_after(t, j).0 == line
    &&& (opentide_spec::pos_after(t, j).1 >= col || opentide_spec::is_break_char(t[j]))
}

/// The first char from `j` on where the scan for `(line, col)` stops, or the
/// text's length.
pub open spec fn first_hit(t: Seq<char>, line: nat, col: nat, j: int) -> int
    decreases t.len() - j,
{
    if j >= t.len() {
        t.len() as int
    } else if hits(t, line, col, j) {
        j
    } else {
        first_hit(t, line, col, j + 1)
    }
}

/// The byte offset of the LSP position `(line, col)` in `t`, the reference
/// scan: the first char on `line` at or past `col` (a column past the line's
/// end is where its line break starts), or the text's end.
pub open spec fn offset_at(t: Seq<char>, line: nat, col: nat) -> nat {
    opentide_spec::utf8_len(t.take(first_hit(t, line, col, 0)))
}

/// Where the scan stops, from any `j` up to the first stop.
proof fn lemma_first_hit_from(t: Seq<char>, line: nat, col: nat, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
        forall|j: int| a <= j < b ==> !#[trigger] hits(t, line, col, j),
    ensures
        first_hit(t, line, col, a) == first_hit(t, line, col, b),
    decreases b - a,
{
    if a < b {
        lemma_first_hit_from(t, line, col, a + 1, b);
    }
}

/// Whether chars `a..b` of `t` are all ASCII.
pub open spec fn all_ascii(t: Seq<char>, a: int, b: int) -> bool {
    forall|c: int| a <= c < b ==> (#[trigger] t[c] as u32) < 0x80
}

/// Whether chars `a..b` of `t` hold no line break char (`\n` or `\r`).
pub open spec fn no_break(t: Seq<char>, a: int, b: int) -> bool {
    forall|c: int| a <= c < b ==> !opentide_spec::is_break_char(#[trigger] t[c])
}

/// The bytes a text has past its UTF-16 units: what a byte distance counts
/// beyond a column.
pub open spec fn excess(s: Seq<char>) -> int {
    opentide_spec::utf8_len(s) - opentide_spec::utf16_len(s)
}

/// The excess of the first `b` chars is that of the first `a` plus that of
/// the chars between, which is never negative and nothing for ASCII.
proof fn lemma_excess_split(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
    ensures
        excess(t.take(b)) == excess(t.take(a)) + excess(t.subrange(a, b)),
        excess(t.subrange(a, b)) >= 0,
        excess(t.subrange(a, b)) <= opentide_spec::utf8_len(t.subrange(a, b)),
        all_ascii(t, a, b) ==> excess(t.subrange(a, b)) == 0 && opentide_spec::utf8_len(
            t.subrange(a, b),
        ) == b - a,
{
    opentide_spec::lemma_utf16_split(t, a, b);
    opentide_spec::lemma_lengths_bounded(t.subrange(a, b));
    if all_ascii(t, a, b) {
        let s = t.subrange(a, b);
        assert forall|i: int| 0 <= i < s.len() implies (s[i] as u32) < 0x80 by {
            assert(s[i] == t[a + i]);
        }
        opentide_spec::lemma_ascii_lengths(s);
    }
}

/// The char just past line `j`'s content, for lines starting at `ls` in the
/// first `end` chars of `t`: where its line break starts, or the end.
pub open spec fn line_end(t: Seq<char>, ls: Seq<int>, end: int, j: int) -> int {
    if j + 1 < ls.len() {
        opentide_spec::break_start(t, ls[j + 1])
    } else {
        end
    }
}

/// Chars between the non-ASCII chars `wc[k - 1]` and `wc[k]` (the start
/// before the first, `end` after the last), all ASCII.
pub open spec fn ascii_gap(t: Seq<char>, wc: Seq<int>, k: int, end: int) -> bool {
    all_ascii(
        t,
        if k == 0 {
            0
        } else {
            wc[k - 1] + 1
        },
        if k == wc.len() {
            end
        } else {
            wc[k]
        },
    )
}

/// The lines of `t`'s first `end` chars, read as a text of their own (a `\r`
/// at the end is a lone one), start at chars `ls`: the first at 0, each other
/// after a line break (`\n`, `\r\n` or a lone `\r`, LSP 3.17, #2849), in
/// order, each line's content (up to where its break starts) holding no
/// break char.
pub open spec fn lines_wf(t: Seq<char>, ls: Seq<int>, end: int) -> bool {
    &&& 0 <= end <= t.len()
    &&& ls.len() >= 1
    &&& ls[0] == 0
    &&& forall|j: int| 0 <= j < ls.len() ==> 0 <= #[trigger] ls[j] <= end
    &&& forall|j: int| 0 < j < ls.len() ==> opentide_spec::ends_break(t, #[trigger] ls[j] - 1, end)
    &&& forall|i: int, j: int| 0 <= i < j < ls.len() ==> #[trigger] ls[i] < #[trigger] ls[j]
    &&& forall|j: int| 0 <= j < ls.len() ==> ls[j] <= #[trigger] line_end(t, ls, end, j)
    &&& forall|j: int| 0 <= j < ls.len() ==> #[trigger] no_break(t, ls[j], line_end(t, ls, end, j))
}

/// `wide` lists the non-ASCII chars of `t`'s first `end` (at `wc`), in
/// order, with their byte offset and the [`excess`] up to and including
/// each.
pub open spec fn wide_wf(t: Seq<char>, wc: Seq<int>, wide: Seq<(usize, usize)>, end: int) -> bool {
    &&& wide.len() == wc.len()
    &&& forall|k: int|
        0 <= k < wc.len() ==> {
            &&& 0 <= #[trigger] wc[k] < end
            &&& (t[wc[k]] as u32) >= 0x80
            &&& wide[k].0 == opentide_spec::utf8_len(t.take(wc[k]))
            &&& wide[k].1 == excess(t.take(wc[k] + 1))
        }
    &&& forall|i: int, k: int| 0 <= i < k < wc.len() ==> #[trigger] wc[i] < #[trigger] wc[k]
    &&& forall|k: int| 0 <= k <= wc.len() ==> #[trigger] ascii_gap(t, wc, k, end)
}

/// `crlf` says of each line but the last whether its break is two chars.
pub open spec fn crlf_ok(t: Seq<char>, ls: Seq<int>, end: int, crlf: Seq<bool>) -> bool {
    &&& crlf.len() + 1 == ls.len()
    &&& forall|j: int|
        0 <= j < crlf.len() ==> #[trigger] crlf[j] == (ls[j + 1] - line_end(t, ls, end, j) == 2)
}

/// The table's vectors describe `t`'s first `end` chars, lines `ls` and
/// non-ASCII chars `wc`: each line's first byte, whether each line but the
/// last open one (`ascii` one shorter while building) is ASCII, the wide
/// chars, whether each closed line's break is a `\r\n`.
pub open spec fn table_upto(
    t: Seq<char>,
    end: int,
    ls: Seq<int>,
    wc: Seq<int>,
    starts: Seq<usize>,
    ascii: Seq<bool>,
    wide: Seq<(usize, usize)>,
    crlf: Seq<bool>,
) -> bool {
    &&& lines_wf(t, ls, end)
    &&& starts.len() == ls.len()
    &&& forall|j: int|
        0 <= j < ls.len() ==> #[trigger] starts[j] == opentide_spec::utf8_len(t.take(ls[j]))
    &&& ascii.len() <= ls.len()
    &&& forall|j: int|
        0 <= j < ascii.len() ==> #[trigger] ascii[j] == all_ascii(t, ls[j], line_end(t, ls, end, j))
    &&& wide_wf(t, wc, wide, end)
    &&& crlf_ok(t, ls, end, crlf)
}

/// Chars `a..b` hold no break char, and one more that holds none still holds
/// none.
proof fn lemma_no_break_extend(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b < t.len(),
        no_break(t, a, b),
        !opentide_spec::is_break_char(t[b]),
    ensures
        no_break(t, a, b + 1),
{
    assert forall|c: int| a <= c < b + 1 implies !opentide_spec::is_break_char(#[trigger] t[c]) by {
        if c < b {
            assert(!opentide_spec::is_break_char(t[c]));
        }
    }
}

/// Lines still well formed one char further, when that char is no part of a
/// line break.
proof fn lemma_lines_extend(t: Seq<char>, ls: Seq<int>, i: int)
    requires
        0 <= i < t.len(),
        lines_wf(t, ls, i),
        !opentide_spec::is_break_char(t[i]),
    ensures
        lines_wf(t, ls, i + 1),
{
    let last = ls.len() - 1;
    assert forall|j: int| 0 < j < ls.len() implies opentide_spec::ends_break(
        t,
        #[trigger] ls[j] - 1,
        i + 1,
    ) by {
        assert(opentide_spec::ends_break(t, ls[j] - 1, i));
    }
    assert forall|j: int| 0 <= j < ls.len() implies ls[j] <= #[trigger] line_end(
        t,
        ls,
        i + 1,
        j,
    ) by {
        assert(ls[j] <= line_end(t, ls, i, j));
    }
    assert forall|j: int| 0 <= j < ls.len() implies #[trigger] no_break(
        t,
        ls[j],
        line_end(t, ls, i + 1, j),
    ) by {
        assert(no_break(t, ls[j], line_end(t, ls, i, j)));
        if j == last {
            lemma_no_break_extend(t, ls[j], i);
        }
    }
}

/// Lines well formed one char further, when that char is a line break that
/// is not the `\n` of a `\r\n`: a line starts after it.
proof fn lemma_lines_break(t: Seq<char>, ls: Seq<int>, i: int)
    requires
        0 <= i < t.len(),
        lines_wf(t, ls, i),
        opentide_spec::is_break_char(t[i]),
        !(i > 0 && t[i - 1] == '\r' && t[i] == '\n'),
    ensures
        lines_wf(t, ls.push(i + 1), i + 1),
        line_end(t, ls.push(i + 1), i + 1, ls.len() - 1) == i,
{
    let ls2 = ls.push(i + 1);
    let last = ls.len() - 1;
    assert(opentide_spec::break_start(t, i + 1) == i);
    assert forall|j: int| 0 <= j < ls2.len() implies 0 <= #[trigger] ls2[j] <= i + 1 by {
        if j < ls.len() {
            assert(ls2[j] == ls[j]);
        }
    }
    assert forall|j: int| 0 < j < ls2.len() implies opentide_spec::ends_break(
        t,
        #[trigger] ls2[j] - 1,
        i + 1,
    ) by {
        if j < ls.len() {
            assert(ls2[j] == ls[j]);
            assert(opentide_spec::ends_break(t, ls[j] - 1, i));
        }
    }
    assert forall|a: int, j: int| 0 <= a < j < ls2.len() implies #[trigger] ls2[a]
        < #[trigger] ls2[j] by {
        if j < ls.len() {
            assert(ls[a] < ls[j]);
        } else {
            assert(ls[a] <= i);
        }
    }
    assert forall|j: int| 0 <= j < ls2.len() implies ls2[j] <= #[trigger] line_end(
        t,
        ls2,
        i + 1,
        j,
    ) by {
        if j < ls.len() {
            assert(ls2[j] == ls[j]);
            assert(ls[j] <= line_end(t, ls, i, j));
            if j + 1 < ls.len() {
                assert(ls2[j + 1] == ls[j + 1]);
            }
        }
    }
    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] no_break(
        t,
        ls2[j],
        line_end(t, ls2, i + 1, j),
    ) by {
        if j < ls.len() {
            assert(ls2[j] == ls[j]);
            assert(no_break(t, ls[j], line_end(t, ls, i, j)));
            if j + 1 < ls.len() {
                assert(ls2[j + 1] == ls[j + 1]);
            }
        } else {
            assert(no_break(t, i + 1, i + 1));
        }
    }
}

/// Lines well formed one char further, when that char is the `\n` of a
/// `\r\n`: the line the `\r` started after is the one this `\n` ends, so its
/// start moves past it.
proof fn lemma_lines_crlf(t: Seq<char>, ls: Seq<int>, i: int)
    requires
        0 < i < t.len(),
        t[i - 1] == '\r',
        t[i] == '\n',
        lines_wf(t, ls, i),
    ensures
        ls.len() >= 2,
        ls.last() == i,
        lines_wf(t, ls.update(ls.len() - 1, i + 1), i + 1),
        line_end(t, ls.update(ls.len() - 1, i + 1), i + 1, ls.len() - 2) == i - 1,
        line_end(t, ls, i, ls.len() - 2) == i - 1,
{
    let last = ls.len() - 1;
    assert(line_end(t, ls, i, last) == i);
    assert(ls[last] <= i);
    assert(no_break(t, ls[last], i));
    if ls[last] < i {
        assert(!opentide_spec::is_break_char(t[i - 1]));
    }
    assert(ls[last] == i);
    assert(last >= 1) by {
        if last == 0 {
            assert(ls[0] == 0);
        }
    }
    let ls2 = ls.update(last, i + 1);
    assert(opentide_spec::break_start(t, i + 1) == i - 1);
    assert(opentide_spec::break_start(t, i) == i - 1);
    assert forall|j: int| 0 <= j < ls2.len() implies 0 <= #[trigger] ls2[j] <= i + 1 by {
        if j < last {
            assert(ls2[j] == ls[j]);
        }
    }
    assert forall|j: int| 0 < j < ls2.len() implies opentide_spec::ends_break(
        t,
        #[trigger] ls2[j] - 1,
        i + 1,
    ) by {
        if j < last {
            assert(ls2[j] == ls[j]);
            assert(ls[j] < ls[last]);
            assert(opentide_spec::ends_break(t, ls[j] - 1, i));
        }
    }
    assert forall|a: int, j: int| 0 <= a < j < ls2.len() implies #[trigger] ls2[a]
        < #[trigger] ls2[j] by {
        if j < last {
            assert(ls[a] < ls[j]);
        } else {
            assert(ls[a] < ls[last]);
        }
    }
    assert forall|j: int| 0 <= j < ls2.len() implies ls2[j] <= #[trigger] line_end(
        t,
        ls2,
        i + 1,
        j,
    ) by {
        if j < last {
            assert(ls2[j] == ls[j]);
            assert(ls[j] <= line_end(t, ls, i, j));
            if j + 1 < last {
                assert(ls2[j + 1] == ls[j + 1]);
            }
        }
    }
    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] no_break(
        t,
        ls2[j],
        line_end(t, ls2, i + 1, j),
    ) by {
        if j < last {
            assert(ls2[j] == ls[j]);
            assert(no_break(t, ls[j], line_end(t, ls, i, j)));
            if j + 1 < last {
                assert(ls2[j + 1] == ls[j + 1]);
            }
        } else {
            assert(no_break(t, i + 1, i + 1));
        }
    }
}

/// The ASCII gaps still hold one char further, when that char is ASCII.
proof fn lemma_gaps_extend(t: Seq<char>, wc: Seq<int>, wide: Seq<(usize, usize)>, i: int)
    requires
        0 <= i < t.len(),
        wide_wf(t, wc, wide, i),
        (t[i] as u32) < 0x80,
    ensures
        wide_wf(t, wc, wide, i + 1),
{
    assert forall|k: int| 0 <= k <= wc.len() implies #[trigger] ascii_gap(t, wc, k, i + 1) by {
        assert(ascii_gap(t, wc, k, i));
    }
}

/// A line break char is ASCII, and a non-ASCII char is none.
proof fn lemma_break_ascii(c: char)
    ensures
        opentide_spec::is_break_char(c) ==> (c as u32) < 0x80,
        (c as u32) >= 0x80 ==> !opentide_spec::is_break_char(c),
{
    if c == '\n' {
        assert(c as u32 == 10u32);
    }
    if c == '\r' {
        assert(c as u32 == 13u32);
    }
}

/// A line break (not the `\n` of a `\r\n`) read into the table: a line ends
/// and the next starts after it.
proof fn lemma_build_break(
    t: Seq<char>,
    i: int,
    ls: Seq<int>,
    wc: Seq<int>,
    starts: Seq<usize>,
    ascii: Seq<bool>,
    wide: Seq<(usize, usize)>,
    crlf: Seq<bool>,
    line_ascii: bool,
    next: usize,
)
    requires
        0 <= i < t.len(),
        opentide_spec::is_break_char(t[i]),
        !(i > 0 && t[i - 1] == '\r' && t[i] == '\n'),
        table_upto(t, i, ls, wc, starts, ascii, wide, crlf),
        ascii.len() == ls.len() - 1,
        line_ascii == all_ascii(t, ls.last(), i),
        next == opentide_spec::utf8_len(t.take(i + 1)),
    ensures
        table_upto(
            t,
            i + 1,
            ls.push(i + 1),
            wc,
            starts.push(next),
            ascii.push(line_ascii),
            wide,
            crlf.push(false),
        ),
{
    lemma_lines_break(t, ls, i);
    lemma_break_ascii(t[i]);
    lemma_gaps_extend(t, wc, wide, i);
    let ls2 = ls.push(i + 1);
    let a2 = ascii.push(line_ascii);
    let c2 = crlf.push(false);
    assert forall|j: int| 0 <= j < a2.len() implies #[trigger] a2[j] == all_ascii(
        t,
        ls2[j],
        line_end(t, ls2, i + 1, j),
    ) by {
        assert(ls2[j] == ls[j]);
        if j < ascii.len() {
            assert(ascii[j] == all_ascii(t, ls[j], line_end(t, ls, i, j)));
            assert(ls2[j + 1] == ls[j + 1]);
        }
    }
    let s2 = starts.push(next);
    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] s2[j] == opentide_spec::utf8_len(
        t.take(ls2[j]),
    ) by {
        if j < ls.len() {
            assert(starts[j] == opentide_spec::utf8_len(t.take(ls[j])));
        }
    }
    assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == (ls2[j + 1] - line_end(
        t,
        ls2,
        i + 1,
        j,
    ) == 2) by {
        if j < crlf.len() {
            assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
            assert(ls2[j + 1] == ls[j + 1]);
            if j + 2 < ls.len() {
                assert(ls2[j + 2] == ls[j + 2]);
            }
        }
    }
}

/// The `\n` of a `\r\n` read into the table: the empty line the `\r` opened
/// moves on past it, and the line before it ends in a two-char break.
proof fn lemma_build_crlf(
    t: Seq<char>,
    i: int,
    ls: Seq<int>,
    wc: Seq<int>,
    starts: Seq<usize>,
    ascii: Seq<bool>,
    wide: Seq<(usize, usize)>,
    crlf: Seq<bool>,
    next: usize,
)
    requires
        0 < i < t.len(),
        t[i - 1] == '\r',
        t[i] == '\n',
        table_upto(t, i, ls, wc, starts, ascii, wide, crlf),
        ascii.len() == ls.len() - 1,
        next == opentide_spec::utf8_len(t.take(i + 1)),
    ensures
        ls.len() >= 2,
        ({
            let last = ls.len() - 1;
            &&& table_upto(
                t,
                i + 1,
                ls.update(last, i + 1),
                wc,
                starts.update(last, next),
                ascii,
                wide,
                crlf.update(last - 1, true),
            )
            &&& all_ascii(t, i + 1, i + 1)
        }),
{
    lemma_lines_crlf(t, ls, i);
    lemma_break_ascii(t[i]);
    lemma_gaps_extend(t, wc, wide, i);
    let last = ls.len() - 1;
    let ls2 = ls.update(last, i + 1);
    let s2 = starts.update(last, next);
    let c2 = crlf.update(last - 1, true);
    assert forall|j: int| 0 <= j < ascii.len() implies #[trigger] ascii[j] == all_ascii(
        t,
        ls2[j],
        line_end(t, ls2, i + 1, j),
    ) by {
        assert(ls2[j] == ls[j]);
        assert(ascii[j] == all_ascii(t, ls[j], line_end(t, ls, i, j)));
        if j + 1 < last {
            assert(ls2[j + 1] == ls[j + 1]);
        }
    }
    assert forall|j: int| 0 <= j < ls2.len() implies #[trigger] s2[j] == opentide_spec::utf8_len(
        t.take(ls2[j]),
    ) by {
        if j < last {
            assert(starts[j] == opentide_spec::utf8_len(t.take(ls[j])));
        }
    }
    assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == (ls2[j + 1] - line_end(
        t,
        ls2,
        i + 1,
        j,
    ) == 2) by {
        if j < last - 1 {
            assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
            assert(ls2[j + 1] == ls[j + 1]);
            if j + 2 < last {
                assert(ls2[j + 2] == ls[j + 2]);
            }
        }
    }
    assert(all_ascii(t, i + 1, i + 1));
}

/// A non-ASCII char read into the table: listed among the wide ones.
proof fn lemma_build_wide(
    t: Seq<char>,
    i: int,
    ls: Seq<int>,
    wc: Seq<int>,
    starts: Seq<usize>,
    ascii: Seq<bool>,
    wide: Seq<(usize, usize)>,
    crlf: Seq<bool>,
    at: usize,
    extra: usize,
)
    requires
        0 <= i < t.len(),
        (t[i] as u32) >= 0x80,
        table_upto(t, i, ls, wc, starts, ascii, wide, crlf),
        ascii.len() == ls.len() - 1,
        at == opentide_spec::utf8_len(t.take(i)),
        extra == excess(t.take(i + 1)),
    ensures
        table_upto(t, i + 1, ls, wc.push(i), starts, ascii, wide.push((at, extra)), crlf),
        !all_ascii(t, ls.last(), i + 1),
{
    lemma_break_ascii(t[i]);
    lemma_lines_extend(t, ls, i);
    assert forall|j: int| 0 <= j < ascii.len() implies #[trigger] ascii[j] == all_ascii(
        t,
        ls[j],
        line_end(t, ls, i + 1, j),
    ) by {
        assert(ascii[j] == all_ascii(t, ls[j], line_end(t, ls, i, j)));
    }
    assert forall|j: int| 0 <= j < crlf.len() implies #[trigger] crlf[j] == (ls[j + 1] - line_end(
        t,
        ls,
        i + 1,
        j,
    ) == 2) by {
        assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
    }
    let wc2 = wc.push(i);
    let w2 = wide.push((at, extra));
    assert forall|k: int| 0 <= k <= wc2.len() implies #[trigger] ascii_gap(t, wc2, k, i + 1) by {
        if k < wc.len() {
            assert(ascii_gap(t, wc, k, i));
            assert(wc2[k] == wc[k]);
            if k > 0 {
                assert(wc2[k - 1] == wc[k - 1]);
            }
        } else if k == wc.len() {
            assert(ascii_gap(t, wc, k, i));
            if k > 0 {
                assert(wc2[k - 1] == wc[k - 1]);
            }
        } else {
            assert(wc2[k - 1] == i);
        }
    }
    assert forall|a: int, k: int| 0 <= a < k < wc2.len() implies #[trigger] wc2[a]
        < #[trigger] wc2[k] by {
        if k < wc.len() {
            assert(wc[a] < wc[k]);
        } else {
            assert(wc[a] < i);
        }
    }
    assert forall|k: int| 0 <= k < wc2.len() implies {
        &&& 0 <= #[trigger] wc2[k] < i + 1
        &&& (t[wc2[k]] as u32) >= 0x80
        &&& w2[k].0 == opentide_spec::utf8_len(t.take(wc2[k]))
        &&& w2[k].1 == excess(t.take(wc2[k] + 1))
    } by {
        if k < wc.len() {
            assert(wc2[k] == wc[k] && w2[k] == wide[k]);
        }
    }
    assert(wide_wf(t, wc2, w2, i + 1));
    assert(ls.last() <= i) by {
        assert(ls[ls.len() - 1] <= i);
    }
}

/// An ASCII char that is no part of a line break read into the table.
proof fn lemma_build_ascii(
    t: Seq<char>,
    i: int,
    ls: Seq<int>,
    wc: Seq<int>,
    starts: Seq<usize>,
    ascii: Seq<bool>,
    wide: Seq<(usize, usize)>,
    crlf: Seq<bool>,
)
    requires
        0 <= i < t.len(),
        !opentide_spec::is_break_char(t[i]),
        (t[i] as u32) < 0x80,
        table_upto(t, i, ls, wc, starts, ascii, wide, crlf),
        ascii.len() == ls.len() - 1,
    ensures
        table_upto(t, i + 1, ls, wc, starts, ascii, wide, crlf),
        all_ascii(t, ls.last(), i + 1) == all_ascii(t, ls.last(), i),
{
    lemma_lines_extend(t, ls, i);
    lemma_gaps_extend(t, wc, wide, i);
    assert forall|j: int| 0 <= j < ascii.len() implies #[trigger] ascii[j] == all_ascii(
        t,
        ls[j],
        line_end(t, ls, i + 1, j),
    ) by {
        assert(ascii[j] == all_ascii(t, ls[j], line_end(t, ls, i, j)));
    }
    assert forall|j: int| 0 <= j < crlf.len() implies #[trigger] crlf[j] == (ls[j + 1] - line_end(
        t,
        ls,
        i + 1,
        j,
    ) == 2) by {
        assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
    }
    assert(ls.last() <= i) by {
        assert(ls[ls.len() - 1] <= i);
    }
}

impl LineTable {
    /// The table is `t`'s: `starts` are the byte offsets of the chars that
    /// start a line, `ascii` says which lines are, `crlf` which breaks are
    /// `\r\n`, `wide` lists the non-ASCII chars in order with their byte
    /// offset and the [`excess`] up to and including each.
    spec fn wf(&self, t: Seq<char>) -> bool {
        &&& table_upto(
            t,
            t.len() as int,
            self.line_chars@,
            self.wide_chars@,
            self.starts@,
            self.ascii@,
            self.wide@,
            self.crlf@,
        )
        &&& self.ascii@.len() == self.line_chars@.len()
    }
}

/// On an ASCII line from char `a` to `le`, the scan for `(gl, gc)` stops
/// `gc` chars in, or at the line's end, and the byte offset is as far in.
proof fn lemma_ascii_line_hit(t: Seq<char>, gl: nat, gc: nat, a: int, le: int)
    requires
        0 <= a <= le <= t.len(),
        all_ascii(t, a, le),
        no_break(t, a, le),
        line_cols(t, gl, a, le),
        le < t.len() ==> hits(t, gl, gc, le),
    ensures
        ({
            let target = if a + gc <= le {
                a + gc
            } else {
                le
            };
            &&& first_hit(t, gl, gc, a) == target
            &&& opentide_spec::utf8_len(t.take(target)) == opentide_spec::utf8_len(t.take(a)) + (
            target - a)
            &&& opentide_spec::utf8_len(t.take(le)) == opentide_spec::utf8_len(t.take(a)) + (le - a)
        }),
{
    reveal(line_cols);
    let target = if a + gc <= le {
        a + gc
    } else {
        le
    };
    assert forall|j: int| a <= j < target implies !#[trigger] hits(t, gl, gc, j) by {
        assert(all_ascii(t, a, j));
        lemma_excess_split(t, a, j);
        assert(opentide_spec::pos_after(t, j) == (gl, opentide_spec::utf16_len(t.subrange(a, j))));
    }
    lemma_first_hit_from(t, gl, gc, a, target);
    assert(all_ascii(t, a, target));
    lemma_excess_split(t, a, target);
    opentide_spec::lemma_utf16_split(t, a, target);
    lemma_excess_split(t, a, le);
    opentide_spec::lemma_utf16_split(t, a, le);
    if target < le {
        assert(opentide_spec::pos_after(t, target) == (
            gl,
            opentide_spec::utf16_len(t.subrange(a, target)),
        ));
        assert(hits(t, gl, gc, target));
    } else if le == t.len() {
        assert(first_hit(t, gl, gc, le) == le);
    }
}

/// Every char `j` from `a` to `le` is on line `gl`, at the UTF-16 length
/// of `t[a..j]`.
#[verifier::opaque]
pub open spec fn line_cols(t: Seq<char>, gl: nat, a: int, le: int) -> bool {
    forall|j: int|
        a <= j <= le ==> #[trigger] opentide_spec::pos_after(t, j) == (
            gl,
            opentide_spec::utf16_len(t.subrange(a, j)),
        )
}

/// One char along a line, short of the column: no stop there, and the
/// column moves by its UTF-16 length.
proof fn lemma_line_step(t: Seq<char>, gl: nat, gc: nat, a: int, le: int, j: int)
    requires
        0 <= a <= j < le <= t.len(),
        line_cols(t, gl, a, le),
        no_break(t, a, le),
        opentide_spec::utf16_len(t.subrange(a, j)) < gc,
    ensures
        first_hit(t, gl, gc, j) == first_hit(t, gl, gc, j + 1),
        opentide_spec::utf16_len(t.subrange(a, j + 1)) == opentide_spec::utf16_len(t.subrange(a, j))
            + opentide_spec::char_utf16_len(t[j]),
{
    reveal(line_cols);
    assert(opentide_spec::pos_after(t, j) == (gl, opentide_spec::utf16_len(t.subrange(a, j))));
    assert(!opentide_spec::is_break_char(t[j]));
    assert(!hits(t, gl, gc, j));
    assert(t.subrange(a, j + 1).drop_last() =~= t.subrange(a, j));
}

/// At the column, on the line: the scan stops there.
proof fn lemma_line_stop(t: Seq<char>, gl: nat, gc: nat, a: int, le: int, j: int)
    requires
        0 <= a <= j < le <= t.len(),
        line_cols(t, gl, a, le),
        opentide_spec::utf16_len(t.subrange(a, j)) >= gc,
    ensures
        first_hit(t, gl, gc, j) == j,
{
    reveal(line_cols);
    assert(opentide_spec::pos_after(t, j) == (gl, opentide_spec::utf16_len(t.subrange(a, j))));
    assert(hits(t, gl, gc, j));
}

/// A line break at char `k` of `t` is the line break at its byte offset in
/// the bytes: `opentide_spec::line_break_at` is `text::line_break_len`
/// (`\r` and `\n` are ASCII, so no other char holds their bytes).
pub proof fn lemma_break_bytes_at(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
    ensures
        crate::text::line_break_len(
            vstd::utf8::encode_utf8(t),
            opentide_spec::utf8_len(t.take(k)) as int,
        ) == opentide_spec::line_break_at(t, k),
{
    opentide_spec::lemma_encode_utf8_take(t, k);
    opentide_spec::lemma_encode_utf8_len(t);
    let b = vstd::utf8::encode_utf8(t);
    let n = opentide_spec::utf8_len(t);
    let s = opentide_spec::utf8_len(t.take(k)) as int;
    if k == t.len() {
        assert(t.take(k) =~= t);
    } else {
        lemma_byte_is_break(t, k);
        opentide_spec::lemma_prefix_monotonic(t, k + 1, t.len() as int);
        assert(t.take(t.len() as int) =~= t);
        if t[k] == '\r' {
            lemma_break_ascii(t[k]);
            assert(opentide_spec::char_utf8_len(t[k]) == 1);
            if k + 1 < t.len() {
                lemma_byte_is_break(t, k + 1);
                opentide_spec::lemma_encode_utf8_take(t, k + 1);
                assert(opentide_spec::utf8_len(t.take(k + 1)) == s + 1);
                opentide_spec::lemma_prefix_strict(t, k + 1, k + 2);
                opentide_spec::lemma_prefix_monotonic(t, k + 2, t.len() as int);
            }
        }
    }
}

/// The first byte of char `k` is `\n` or `\r` exactly when the char is.
proof fn lemma_byte_is_break(t: Seq<char>, k: int)
    requires
        0 <= k < t.len(),
    ensures
        (vstd::utf8::encode_utf8(t)[opentide_spec::utf8_len(t.take(k)) as int] == 10u8) == (t[k]
            == '\n'),
        (vstd::utf8::encode_utf8(t)[opentide_spec::utf8_len(t.take(k)) as int] == 13u8) == (t[k]
            == '\r'),
{
    opentide_spec::lemma_encode_utf8_take(t, k);
    opentide_spec::lemma_encode_scalar(t[k]);
    let s = opentide_spec::utf8_len(t.take(k)) as int;
    assert(vstd::utf8::encode_utf8(t)[s] == vstd::utf8::encode_scalar(t[k] as u32)[0]);
    assert(vstd::utf8::encode_scalar(t[k] as u32)[0] == 10u8 <==> t[k] == '\n');
    if (t[k] as u32) < 0x80 {
        assert(t[k] == '\r' <==> (t[k] as u32) == 13u32);
    }
}

impl LineTable {
    /// Line `l` of the table holds char index `k`: the line `k`'s position
    /// is on, and its column is the UTF-16 length from the line's start to
    /// `k` or, between the `\r` and the `\n` of a `\r\n` (no position), to
    /// where the `\r` starts: the line's content ends.
    proof fn lemma_line_of(&self, t: Seq<char>, k: int, l: int)
        requires
            self.wf(t),
            0 <= k <= t.len(),
            0 <= l < self.line_chars@.len(),
            self.line_chars@[l] <= k,
            l + 1 < self.line_chars@.len() ==> k < self.line_chars@[l + 1],
        ensures
            ({
                let le = line_end(t, self.line_chars@, t.len() as int, l);
                &&& k <= le || (k == le + 1 && opentide_spec::in_crlf(t, k))
                &&& opentide_spec::pos_after(t, k) == (
                    l as nat,
                    opentide_spec::utf16_len(
                        t.subrange(
                            self.line_chars@[l],
                            if k <= le {
                                k
                            } else {
                                le
                            },
                        ),
                    ),
                )
            }),
    {
        lemma_lines_pos(t, self.line_chars@, k, l);
    }

    /// A line's break is one or two chars, each a byte: the next line starts
    /// that many bytes after the content ends, and `crlf` says which.
    proof fn lemma_break_bytes(&self, t: Seq<char>, l: int)
        requires
            self.wf(t),
            0 <= l,
            l + 1 < self.line_chars@.len(),
        ensures
            ({
                let ls = self.line_chars@;
                let le = line_end(t, ls, t.len() as int, l);
                &&& le < ls[l + 1]
                &&& ls[l + 1] - le == 1 || ls[l + 1] - le == 2
                &&& (self.crlf@[l] <==> ls[l + 1] - le == 2)
                &&& self.starts@[l + 1] == opentide_spec::utf8_len(t.take(le)) + (ls[l + 1] - le)
            }),
    {
        let ls = self.line_chars@;
        let le = line_end(t, ls, t.len() as int, l);
        let p = ls[l + 1];
        assert(opentide_spec::ends_break(t, p - 1, t.len() as int));
        assert(ls[l] < p);
        assert(self.crlf@[l] == (p - le == 2));
        opentide_spec::lemma_lead_byte(t, le);
        lemma_break_ascii(t[le]);
        if le == p - 2 {
            opentide_spec::lemma_lead_byte(t, le + 1);
            lemma_break_ascii(t[le + 1]);
        }
    }

    /// The table's lines are the line reader's: each line but the last ends
    /// where a line break starts (`text::line_break_len`, the length of the
    /// break that `next_line_in` reads), the next line starts where that break
    /// ends, and the last ends at the text's end.
    proof fn lemma_table_lines(&self, t: Seq<char>, l: int)
        requires
            self.wf(t),
            0 <= l < self.line_chars@.len(),
        ensures
            ({
                let ls = self.line_chars@;
                let c = opentide_spec::utf8_len(t.take(line_end(t, ls, t.len() as int, l)));
                let b = vstd::utf8::encode_utf8(t);
                &&& l + 1 < ls.len() ==> crate::text::line_break_len(b, c as int) > 0
                    && self.starts@[l + 1] == c + crate::text::line_break_len(b, c as int)
                &&& l + 1 == ls.len() ==> c == b.len()
            }),
    {
        let ls = self.line_chars@;
        let le = line_end(t, ls, t.len() as int, l);
        if l + 1 < ls.len() {
            self.lemma_break_bytes(t, l);
            lemma_break_bytes_at(t, le);
            assert(opentide_spec::line_break_at(t, le) == ls[l + 1] - le);
        } else {
            assert(t.take(t.len() as int) =~= t);
            opentide_spec::lemma_encode_utf8_len(t);
        }
    }

    /// Line `l` starts at (`l`, 0).
    proof fn lemma_line_start(&self, t: Seq<char>, l: int)
        requires
            self.wf(t),
            0 <= l < self.line_chars@.len(),
        ensures
            opentide_spec::pos_after(t, self.line_chars@[l]) == (l as nat, 0nat),
    {
        lemma_lines_start(t, self.line_chars@, l);
    }

    /// The line that holds char `k`, found from line `j` down.
    proof fn find_line(&self, t: Seq<char>, k: int, j: int) -> (l: int)
        requires
            self.wf(t),
            0 <= k <= t.len(),
            0 <= j < self.line_chars@.len(),
            j + 1 < self.line_chars@.len() ==> k < self.line_chars@[j + 1],
        ensures
            0 <= l <= j,
            self.line_chars@[l] <= k,
            l + 1 < self.line_chars@.len() ==> k < self.line_chars@[l + 1],
        decreases j,
    {
        if self.line_chars@[j] <= k {
            j
        } else {
            self.find_line(t, k, j - 1)
        }
    }

    /// A line of the table, as the scan for `(l, gc)` sees it: no stop
    /// before it, every char on it at column the UTF-16 length from its
    /// start, its end a stop (or the text's end), and its end's byte offset.
    proof fn lemma_line_span(&self, t: Seq<char>, l: int, gc: nat)
        requires
            self.wf(t),
            0 <= l < self.line_chars@.len(),
        ensures
            ({
                let ls = self.line_chars@;
                let le = line_end(t, ls, t.len() as int, l);
                &&& 0 <= ls[l] <= le <= t.len()
                &&& first_hit(t, l as nat, gc, 0) == first_hit(t, l as nat, gc, ls[l])
                &&& le < t.len() ==> hits(t, l as nat, gc, le)
                &&& no_break(t, ls[l], le)
                &&& line_cols(t, l as nat, ls[l], le)
                &&& l + 1 < ls.len() ==> opentide_spec::utf8_len(t.take(le)) as int
                    == self.starts@[l + 1] - (if self.crlf@[l] {
                    2int
                } else {
                    1int
                })
                &&& l + 1 == ls.len() ==> opentide_spec::utf8_len(t.take(le))
                    == opentide_spec::utf8_len(t)
                &&& self.starts@[l] == opentide_spec::utf8_len(t.take(ls[l]))
                &&& self.ascii@[l] == all_ascii(t, ls[l], le)
            }),
    {
        let ls = self.line_chars@;
        let le = line_end(t, ls, t.len() as int, l);
        let gl = l as nat;
        assert(no_break(t, ls[l], le));
        assert forall|j: int| 0 <= j < ls[l] implies !#[trigger] hits(t, gl, gc, j) by {
            let jl = self.find_line(t, j, ls.len() - 1);
            self.lemma_line_of(t, j, jl);
            if jl > l {
                assert(ls[l] < ls[jl]);
            }
        }
        lemma_first_hit_from(t, gl, gc, 0, ls[l]);
        if l + 1 < ls.len() {
            assert(ls[l] < ls[l + 1]);
            self.lemma_break_bytes(t, l);
            assert(self.starts@[l + 1] == opentide_spec::utf8_len(t.take(ls[l + 1])));
        } else {
            assert(t.take(t.len() as int) =~= t);
        }
        assert forall|j: int| ls[l] <= j <= le implies #[trigger] opentide_spec::pos_after(t, j)
            == (l as nat, opentide_spec::utf16_len(t.subrange(ls[l], j))) by {
            self.lemma_line_of(t, j, l);
        }
        reveal(line_cols);
        if le < t.len() {
            assert(opentide_spec::pos_after(t, le).0 == gl);
            if l + 1 < ls.len() {
                let p = ls[l + 1];
                assert(opentide_spec::ends_break(t, p - 1, t.len() as int));
                assert(opentide_spec::is_break_char(t[le]));
            }
        }
    }

    /// Line `j` starts at char `j` or later: lines are not empty but for
    /// their `\n`.
    proof fn lemma_index_at_least(&self, t: Seq<char>, j: int)
        requires
            self.wf(t),
            0 <= j < self.line_chars@.len(),
        ensures
            j <= self.line_chars@[j],
        decreases j,
    {
        if j > 0 {
            self.lemma_index_at_least(t, j - 1);
            assert(self.line_chars@[j - 1] < self.line_chars@[j]);
        }
    }
}

/// A line break char before `b`, unless it is the `\r` of a `\r\n` cut at `b`,
/// ends a line: the position moves to a later one.
proof fn lemma_line_break_step(t: Seq<char>, b: int)
    requires
        1 <= b <= t.len(),
        opentide_spec::is_break_char(t[b - 1]),
        !opentide_spec::in_crlf(t, b),
    ensures
        opentide_spec::pos_after(t, b - 1).0 < opentide_spec::pos_after(t, b).0,
{
    reveal_with_fuel(opentide_spec::pos_of, 3);
    let p = t.take(b);
    let q = t.take(b - 1);
    assert(p.drop_last() =~= q);
    assert(p.last() == t[b - 1]);
    if b >= 2 {
        assert(p[p.len() - 2] == t[b - 2]);
        let r = t.take(b - 2);
        assert(q.drop_last() =~= r);
        assert(q.last() == t[b - 2]);
        assert(r.push(t[b - 2]) =~= q);
        opentide_spec::lemma_pos_of_push(r, t[b - 2]);
    }
}

/// Lines never go back, and a line break between two prefixes moves the
/// later one's line on (but for the `\r` of a `\r\n` cut at the later one).
proof fn lemma_line_monotone(t: Seq<char>, a: int, b: int)
    requires
        0 <= a <= b <= t.len(),
    ensures
        opentide_spec::pos_after(t, a).0 <= opentide_spec::pos_after(t, b).0,
        forall|m: int|
            a <= m < b && #[trigger] opentide_spec::is_break_char(t[m]) && !(m + 1 == b
                && opentide_spec::in_crlf(t, b)) ==> opentide_spec::pos_after(t, a).0
                < opentide_spec::pos_after(t, b).0,
    decreases b - a,
{
    if a < b {
        lemma_line_monotone(t, a, b - 1);
        opentide_spec::lemma_pos_after_monotone(t, b - 1, b);
        if opentide_spec::is_break_char(t[b - 1]) && !opentide_spec::in_crlf(t, b) {
            lemma_line_break_step(t, b);
        }
        assert forall|m: int|
            a <= m < b && #[trigger] opentide_spec::is_break_char(t[m]) && !(m + 1 == b
                && opentide_spec::in_crlf(t, b)) implies opentide_spec::pos_after(t, a).0
            < opentide_spec::pos_after(t, b).0 by {
            if m < b - 1 && !(opentide_spec::is_break_char(t[b - 1]) && !opentide_spec::in_crlf(
                t,
                b,
            )) {
                assert(!opentide_spec::in_crlf(t, b - 1));
            }
        }
    }
}

/// Round trip on every char boundary but between the `\r` and the `\n` of a
/// `\r\n` (no position there, so none reads back): the offset of char `k`
/// covers `k` chars, and [`offset_at`] its position is that offset again.
pub proof fn lemma_round_trip(t: Seq<char>, k: int)
    requires
        0 <= k <= t.len(),
        !opentide_spec::in_crlf(t, k),
    ensures
        opentide_spec::chars_within(t, opentide_spec::utf8_len(t.take(k))) == k,
        offset_at(t, opentide_spec::pos_after(t, k).0, opentide_spec::pos_after(t, k).1)
            == opentide_spec::utf8_len(t.take(k)),
{
    if k < t.len() {
        opentide_spec::lemma_prefix_strict(t, k, k + 1);
    }
    opentide_spec::lemma_chars_within_unique(t, opentide_spec::utf8_len(t.take(k)), k);
    let (l, c) = opentide_spec::pos_after(t, k);
    assert forall|j: int| 0 <= j < k implies !#[trigger] hits(t, l, c, j) by {
        lemma_line_monotone(t, j, k);
        if opentide_spec::pos_after(t, j).0 == l {
            assert(no_break(t, j, k)) by {
                assert forall|m: int| j <= m < k implies !opentide_spec::is_break_char(
                    #[trigger] t[m],
                ) by {
                    if opentide_spec::is_break_char(t[m]) {
                        assert(!(m + 1 == k && opentide_spec::in_crlf(t, k)));
                    }
                }
            }
            assert(!opentide_spec::is_break_char(t[j]));
            assert(!opentide_spec::in_crlf(t, j));
            opentide_spec::lemma_pos_of_line(t, j, k);
            opentide_spec::lemma_lengths_bounded(t.subrange(j, k));
        }
    }
    lemma_first_hit_from(t, l, c, 0, k);
    if k < t.len() {
        assert(hits(t, l, c, k));
    }
}

/// Whether position `(line, column)` comes after `(start_line, start_column)`.
pub open spec fn after(line: nat, column: nat, start_line: nat, start_column: nat) -> bool {
    line > start_line || (line == start_line && column > start_column)
}

/// The 1-based column just after `length` chars, or the largest.
pub open spec fn past_column(length: usize) -> usize {
    if length < usize::MAX {
        (length + 1) as usize
    } else {
        length
    }
}

/// The UTF-16 column of the code-point column `column` of `line` as a spec:
/// the prefix of that many chars, or all of them.
pub open spec fn column16(line: Seq<char>, column: nat) -> nat {
    opentide_spec::utf16_len(
        line.take(
            if column < line.len() {
                column as int
            } else {
                line.len() as int
            },
        ),
    )
}

/// The 0-based code-point column of a 1-based one: a column 0, which no
/// loader reports, is the first.
pub open spec fn zero_based(column: usize) -> nat {
    if column > 0 {
        (column - 1) as nat
    } else {
        0
    }
}

/// The char where the line of the end of `s` starts: just after its last
/// line break char (`\n` or `\r`), or 0.
pub open spec fn line_start(s: Seq<char>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if opentide_spec::is_break_char(s.last()) {
        s.len()
    } else {
        line_start(s.drop_last())
    }
}

/// The char index a position is read at: `k`, but where the `\r` starts
/// between the `\r` and the `\n` of a `\r\n`, which is no position.
pub open spec fn clamped(t: Seq<char>, k: int) -> int {
    if opentide_spec::in_crlf(t, k) {
        k - 1
    } else {
        k
    }
}

/// Line `l` starts at (`l`, 0), cut inside no `\r\n`, and its first char is
/// its line's start.
proof fn lemma_lines_start(t: Seq<char>, ls: Seq<int>, l: int)
    requires
        lines_wf(t, ls, t.len() as int),
        0 <= l < ls.len(),
    ensures
        opentide_spec::pos_of(t.take(ls[l])) == (l as nat, 0nat),
        !opentide_spec::in_crlf(t, ls[l]),
        opentide_spec::pos_after(t, ls[l]) == (l as nat, 0nat),
        line_start(t.take(ls[l])) == ls[l],
    decreases l,
{
    reveal_with_fuel(opentide_spec::pos_of, 3);
    if l > 0 {
        lemma_lines_start(t, ls, l - 1);
        let p = ls[l];
        let q = ls[l - 1];
        let le = line_end(t, ls, t.len() as int, l - 1);
        assert(q < p);
        assert(opentide_spec::ends_break(t, p - 1, t.len() as int));
        assert(q <= le && no_break(t, q, le));
        assert(le == opentide_spec::break_start(t, p));
        opentide_spec::lemma_pos_of_line(t, q, le);
        let s = t.take(p);
        assert(s.drop_last() =~= t.take(p - 1));
        assert(s.last() == t[p - 1]);
        if p >= 2 {
            assert(s[s.len() - 2] == t[p - 2]);
            let u = t.take(p - 1);
            assert(u.drop_last() =~= t.take(p - 2));
            assert(u.last() == t[p - 2]);
        }
        assert(opentide_spec::is_break_char(t[p - 1]));
    } else {
        assert(t.take(0) =~= Seq::<char>::empty());
    }
}

/// Line `line` of `t` starts at byte `byte`: the bytes before the char index
/// at position (`line`, 0), not between a `\r` and its `\n` (which reads as
/// where the `\r` starts).
pub open spec fn line_starts_at(t: Seq<char>, line: nat, byte: nat) -> bool {
    exists|k: int|
        0 <= k <= t.len() && !opentide_spec::in_crlf(t, k) && #[trigger] opentide_spec::pos_after(
            t,
            k,
        ) == (line, 0nat) && byte == opentide_spec::utf8_len(t.take(k))
}

/// Along a line, its start stays where it is.
proof fn lemma_line_start_along(t: Seq<char>, a: int, k: int)
    requires
        0 <= a <= k <= t.len(),
        line_start(t.take(a)) == a,
        no_break(t, a, k),
    ensures
        line_start(t.take(k)) == a,
    decreases k - a,
{
    if k > a {
        lemma_line_start_along(t, a, k - 1);
        assert(t.take(k).drop_last() =~= t.take(k - 1));
        assert(t.take(k).last() == t[k - 1]);
    }
}

/// Line `l` of `ls` holds char index `k`: the line `k`'s position is on,
/// and its column is the UTF-16 length from the line's start to `k` or,
/// between the `\r` and the `\n` of a `\r\n` (no position), to where the
/// `\r` starts: the line's content ends.
proof fn lemma_lines_pos(t: Seq<char>, ls: Seq<int>, k: int, l: int)
    requires
        lines_wf(t, ls, t.len() as int),
        0 <= k <= t.len(),
        0 <= l < ls.len(),
        ls[l] <= k,
        l + 1 < ls.len() ==> k < ls[l + 1],
    ensures
        ({
            let le = line_end(t, ls, t.len() as int, l);
            &&& k <= le || (k == le + 1 && opentide_spec::in_crlf(t, k))
            &&& opentide_spec::pos_after(t, k) == (
                l as nat,
                opentide_spec::utf16_len(
                    t.subrange(
                        ls[l],
                        if k <= le {
                            k
                        } else {
                            le
                        },
                    ),
                ),
            )
        }),
{
    let le = line_end(t, ls, t.len() as int, l);
    lemma_lines_start(t, ls, l);
    assert(no_break(t, ls[l], le));
    if l + 1 < ls.len() {
        let p = ls[l + 1];
        assert(opentide_spec::ends_break(t, p - 1, t.len() as int));
        if le == p - 2 {
            assert(k <= p - 1);
        } else {
            assert(k <= le);
        }
    }
    let kk = if k <= le {
        k
    } else {
        le
    };
    opentide_spec::lemma_pos_of_line(t, ls[l], kk);
    if k <= le {
        if k > ls[l] {
            assert(!opentide_spec::is_break_char(t[k - 1]));
        }
    } else {
        assert(opentide_spec::in_crlf(t, k));
    }
}

/// The break lemmas of the `crlf` flags, for a non-break char, a break and
/// the `\n` of a `\r\n` read one after the other.
proof fn lemma_crlf_extend(t: Seq<char>, ls: Seq<int>, i: int, crlf: Seq<bool>)
    requires
        0 <= i < t.len(),
        crlf_ok(t, ls, i, crlf),
    ensures
        crlf_ok(t, ls, i + 1, crlf),
{
    assert forall|j: int| 0 <= j < crlf.len() implies #[trigger] crlf[j] == (ls[j + 1] - line_end(
        t,
        ls,
        i + 1,
        j,
    ) == 2) by {
        assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
    }
}

/// A break (not the `\n` of a `\r\n`) opens a line that ends in a one-char
/// break.
proof fn lemma_crlf_break(t: Seq<char>, ls: Seq<int>, i: int, crlf: Seq<bool>)
    requires
        0 <= i < t.len(),
        !(i > 0 && t[i - 1] == '\r' && t[i] == '\n'),
        crlf_ok(t, ls, i, crlf),
    ensures
        crlf_ok(t, ls.push(i + 1), i + 1, crlf.push(false)),
{
    let ls2 = ls.push(i + 1);
    let c2 = crlf.push(false);
    assert(opentide_spec::break_start(t, i + 1) == i);
    assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == (ls2[j + 1] - line_end(
        t,
        ls2,
        i + 1,
        j,
    ) == 2) by {
        if j < crlf.len() {
            assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
            assert(ls2[j + 1] == ls[j + 1]);
            if j + 2 < ls.len() {
                assert(ls2[j + 2] == ls[j + 2]);
            }
        }
    }
}

/// The `\n` of a `\r\n` moves the empty line the `\r` opened past it and
/// makes the break before it two chars.
proof fn lemma_crlf_crlf(t: Seq<char>, ls: Seq<int>, i: int, crlf: Seq<bool>)
    requires
        0 < i < t.len(),
        t[i - 1] == '\r',
        t[i] == '\n',
        lines_wf(t, ls, i),
        crlf_ok(t, ls, i, crlf),
    ensures
        ls.len() >= 2,
        crlf_ok(t, ls.update(ls.len() - 1, i + 1), i + 1, crlf.update(ls.len() - 2, true)),
{
    lemma_lines_crlf(t, ls, i);
    let last = ls.len() - 1;
    let ls2 = ls.update(last, i + 1);
    let c2 = crlf.update(last - 1, true);
    assert forall|j: int| 0 <= j < c2.len() implies #[trigger] c2[j] == (ls2[j + 1] - line_end(
        t,
        ls2,
        i + 1,
        j,
    ) == 2) by {
        if j < last - 1 {
            assert(crlf[j] == (ls[j + 1] - line_end(t, ls, i, j) == 2));
            assert(ls2[j + 1] == ls[j + 1]);
            if j + 2 < last {
                assert(ls2[j + 2] == ls[j + 2]);
            }
        }
    }
}

impl CharLines {
    /// The table describes `t`: its lines start at chars `line_chars` (at
    /// 0 and after each line break) and at the bytes `starts`.
    pub closed spec fn wf(&self, t: Seq<char>) -> bool {
        &&& lines_wf(t, self.line_chars@, t.len() as int)
        &&& crlf_ok(t, self.line_chars@, t.len() as int, self.crlf@)
        &&& self.starts@.len() == self.line_chars@.len()
        &&& self.chars@.len() == self.line_chars@.len()
        &&& forall|j: int|
            0 <= j < self.line_chars@.len() ==> #[trigger] self.starts@[j]
                == opentide_spec::utf8_len(t.take(self.line_chars@[j]))
        &&& forall|j: int|
            0 <= j < self.line_chars@.len() ==> #[trigger] self.chars@[j] as int
                == self.line_chars@[j]
    }
}

/// Whether `p` is the position of byte `offset` in the text `t`:
/// [`opentide_spec::pos_after`] the chars that end at or before `offset`
/// ([`opentide_spec::chars_within`]), as `u32`s. What the converters
/// ([`offset_to_position`], [`span_to_range`], [`LineIndex::position`]) prove
/// of their result for a text within the 4 GiB bound
/// ([`opentide_spec::text_within_bound`], #843).
pub open spec fn position_placed(t: Seq<char>, offset: nat, p: Position) -> bool {
    (p.line as nat, p.character as nat) == opentide_spec::pos_after(
        t,
        opentide_spec::chars_within(t, offset) as int,
    )
}

#[expect(
    clippy::elidable_lifetime_names,
    reason = "Verus needs the lifetime named in a spec fn's impl"
)]
impl<'a> LineIndex<'a> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        self.table.wf(self.source@)
    }

    /// The text the index is of.
    pub closed spec fn text(&self) -> Seq<char> {
        self.source@
    }
}

} // verus!

/// Convert an LSP position (UTF-16 columns) to a UTF-8 byte offset, the
/// inverse of [`offset_to_position`]. A column past the end of its line
/// clamps to the line end; a line past the end of the text gives its length.
///
/// Proved (`scan_offset`): the offset is `offset_at`, a char boundary;
/// on every char boundary it inverts [`offset_to_position`]
/// (`lemma_round_trip`).
pub fn position_to_offset(source: &str, position: Position) -> usize {
    scoped::SCANS.with(|scans| scans.set(scans.get() + 1));
    scan_offset(source, position.line, position.character)
}

impl LineTable {
    fn new(source: &str) -> Self {
        scoped::TABLES.with(|tables| tables.set(tables.get() + 1));
        Self::build(source, Self::line_hint(source))
    }

    /// The lines, at most one more than the `\n` and `\r` bytes, counted
    /// ahead of the build (vectorised) so that its per-line vectors are
    /// reserved once.
    fn line_hint(source: &str) -> usize {
        memchr::memchr2_iter(b'\n', b'\r', source.as_bytes()).count() + 1
    }

    /// The position of `offset` in `source`, the text the table was built
    /// from: the same result as [`offset_to_position`] ([`LineTable::position_of`]).
    #[expect(
        clippy::cast_possible_truncation,
        reason = "LSP positions are u32 (lines, UTF-16 units); a document past 4 GiB is out of scope (#843)"
    )]
    fn position(&self, source: &str, offset: usize) -> Position {
        let (line, character) = self.position_of(source, offset);
        Position {
            line: line as u32,
            character: character as u32,
        }
    }
}

impl<'a> LineIndex<'a> {
    pub fn new(source: &'a str) -> Self {
        scoped::TABLES.with(|tables| tables.set(tables.get() + 1));
        Self::from_hint(source, LineTable::line_hint(source))
    }

    /// Same result as [`position_to_offset`]: the byte offset of an LSP
    /// position (UTF-16 columns), a column past its line's end clamping to
    /// that end, a line past the text's end giving its length
    /// (`LineTable::offset_of`, proved equal to `offset_at`).
    pub fn offset(&self, position: Position) -> usize {
        self.table
            .offset_of(self.source, position.line, position.character)
    }
}

/// Runs `run` with the line table of `source` installed, so that
/// [`span_to_range`] and [`offset_to_position`] on this very `source` (the same
/// bytes: the same address and length) search the table instead of scanning
/// from the start. An engine wraps the analysis of a query in it, so that a
/// query with many findings converts them in linear time. The table built
/// before is put back afterwards, even on a panic; when `source`'s is already
/// installed, nothing is built.
pub fn with_line_index<T>(source: &str, run: impl FnOnce() -> T) -> T {
    scoped::with(source, run)
}

/// Whether [`with_line_index`] has installed the line table of this very
/// `source`: then [`span_to_range`] searches it, and a caller that would build
/// a [`LineIndex`] of its own for `source` need not (ADR 0014 §1).
#[must_use]
pub fn line_index_installed(source: &str) -> bool {
    scoped::installed(source)
}

/// How many times [`span_to_range`] and [`offset_to_position`] scanned a text
/// from its start on this thread (no [`with_line_index`] table was installed
/// for it), and [`position_to_offset`], which always does ([`LineIndex::offset`]
/// is its table's). Tests read it to prove an analysis converts its findings through
/// one table (a work count, not a wall clock).
#[doc(hidden)]
pub fn scans_from_the_start() -> usize {
    scoped::SCANS.with(std::cell::Cell::get)
}

/// How many line tables ([`LineIndex::new`], [`with_line_index`]) this thread
/// has built. Tests read it to prove an analysis builds one table for a text
/// and hands it to every pass (ADR 0014 §1, a work count).
#[doc(hidden)]
pub fn line_tables_built() -> usize {
    scoped::TABLES.with(std::cell::Cell::get)
}

mod scoped {
    use super::{LineTable, Position};
    use std::cell::{Cell, RefCell};
    use vstd::prelude::*;

    /// The installed table and the text it is for, by address and length.
    /// While [`with`] runs, that text is borrowed, so no other text can have
    /// its address: a `&str` with the same address and length is the same
    /// bytes.
    struct Installed {
        key: (usize, usize),
        table: LineTable,
    }

    thread_local! {
        static INSTALLED: RefCell<Option<Installed>> = const { RefCell::new(None) };
        pub(super) static SCANS: Cell<usize> = const { Cell::new(0) };
        pub(super) static TABLES: Cell<usize> = const { Cell::new(0) };
    }

    fn key(source: &str) -> (usize, usize) {
        (source.as_ptr() as usize, source.len())
    }

    pub(super) fn with<T>(source: &str, run: impl FnOnce() -> T) -> T {
        struct Restore(Option<Installed>);
        impl Drop for Restore {
            fn drop(&mut self) {
                let previous = self.0.take();
                INSTALLED.with(|installed| *installed.borrow_mut() = previous);
            }
        }
        let current = INSTALLED.with(|installed| {
            installed
                .borrow()
                .as_ref()
                .is_some_and(|table| table.key == key(source))
        });
        if current {
            return run();
        }
        let table = Installed {
            key: key(source),
            table: LineTable::new(source),
        };
        let previous = INSTALLED.with(|installed| installed.replace(Some(table)));
        let _restore = Restore(previous);
        run()
    }

    /// Whether the installed table is `source`'s.
    pub(super) fn installed(source: &str) -> bool {
        INSTALLED.with(|installed| {
            installed
                .borrow()
                .as_ref()
                .is_some_and(|table| table.key == key(source))
        })
    }

    /// The position of `offset` from the installed table, if it is
    /// `source`'s; otherwise `None`, counted as a scan from the start.
    ///
    /// Trusted (docs/internal/proofs.md): the installed table is the one
    /// `with` built for the text at this address and length, borrowed while
    /// it is installed, so it is `source`'s and `LineTable::position_of`
    /// (proved) gives `position_placed`.
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            opentide_spec::text_within_bound(opentide_spec::utf8_len(source@)) ==> (r is Some
                ==> super::position_placed(source@, offset as nat, r->Some_0)),
    )]
    pub(super) fn position(source: &str, offset: usize) -> Option<Position> {
        let found = INSTALLED.with(|installed| {
            installed
                .borrow()
                .as_ref()
                .filter(|table| table.key == key(source))
                .map(|table| table.table.position(source, offset))
        });
        if found.is_none() {
            SCANS.with(|scans| scans.set(scans.get() + 1));
        }
        found
    }
}

/// The length of `text` in UTF-16 code units, the unit of an LSP column.
#[expect(
    clippy::cast_possible_truncation,
    reason = "a char is one or two UTF-16 units"
)]
pub fn utf16_len(text: &str) -> u32 {
    text.chars().map(|c| c.len_utf16() as u32).sum()
}

#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Severity {
    Error,
    Warning,
    Information,
    Hint,
}

impl Severity {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Error => "error",
            Self::Warning => "warning",
            Self::Information => "information",
            Self::Hint => "hint",
        }
    }

    /// A severity named the way hosts name it (`error`, `warning`,
    /// `information` or `info`, `hint`), case-insensitively.
    pub fn parse(value: &str) -> Option<Self> {
        match value.to_ascii_lowercase().as_str() {
            "error" => Some(Self::Error),
            "warning" | "warn" => Some(Self::Warning),
            "information" | "info" => Some(Self::Information),
            "hint" => Some(Self::Hint),
            _ => None,
        }
    }
}

/// Machine-stable diagnostic: a model-validation issue maps onto `{code, field_path, severity}`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub code: String,
    pub severity: Severity,
    pub message: String,
    pub range: Range,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub field_path: Option<Vec<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub suggestion: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub object_uuid: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub object_type: Option<String>,
    /// The dataset the finding says the workspace does not declare, when
    /// declaring it in `visibility.toml` is a way out: what the quick fix
    /// declares, whatever the message's words.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub undeclared: Option<datasets::UndeclaredDataset>,
}

/// What a completion names, which decides the icon an editor shows beside it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CompletionKind {
    /// A word of the language's grammar.
    Keyword,
    /// An operator, or a modifier written like one.
    Operator,
    /// A command of a pipeline.
    Command,
    /// A function, a rule method or a value modifier.
    Function,
    /// A KQL plugin, called with `evaluate`.
    Plugin,
    /// A table.
    Table,
    /// A data type, a data model or an event category.
    Type,
    /// A column of a table or a data model.
    Column,
    /// A key of an object, or a field addressed by its path.
    Property,
    /// A field of an event.
    Field,
    /// A variable the query declares.
    Variable,
    /// A named constant.
    Constant,
    /// A macro.
    Macro,
    /// One of a closed set of values.
    Enum,
    /// A name declared elsewhere: another object, a string of the rule.
    Reference,
    /// A namespace holding other names.
    Module,
    /// A value of an open set, read from the workspace or a tenant.
    Value,
}

impl CompletionKind {
    /// The kind's name, as it is serialised.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Keyword => "keyword",
            Self::Operator => "operator",
            Self::Command => "command",
            Self::Function => "function",
            Self::Plugin => "plugin",
            Self::Table => "table",
            Self::Type => "type",
            Self::Column => "column",
            Self::Property => "property",
            Self::Field => "field",
            Self::Variable => "variable",
            Self::Constant => "constant",
            Self::Macro => "macro",
            Self::Enum => "enum",
            Self::Reference => "reference",
            Self::Module => "module",
            Self::Value => "value",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompletionItem {
    pub label: String,
    pub detail: Option<String>,
    pub kind: CompletionKind,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub documentation: Option<String>,
    /// What an editor shows beside the label, in the list (LSP
    /// `labelDetails.description`): a vocabulary value's name.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub label_detail: Option<String>,
    /// The text an editor filters the item by, when it is more than the
    /// label: a vocabulary value with its name and aliases.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub filter_text: Option<String>,
    /// The text accepting the item inserts, when it is not the label: a
    /// Sysdig policy listed as `<name> · <type> · <id>` inserts its id.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub insert_text: Option<String>,
}

impl CompletionItem {
    pub fn new(label: impl Into<String>, kind: CompletionKind) -> Self {
        Self {
            label: label.into(),
            detail: None,
            kind,
            documentation: None,
            label_detail: None,
            filter_text: None,
            insert_text: None,
        }
    }

    /// The item inserting `text` rather than its label.
    #[must_use]
    pub fn with_insert_text(mut self, text: impl Into<String>) -> Self {
        self.insert_text = Some(text.into());
        self
    }

    /// The item with `label_detail` shown beside its label.
    pub fn with_label_detail(mut self, label_detail: impl Into<String>) -> Self {
        self.label_detail = Some(label_detail.into());
        self
    }

    /// The item with `filter_text` to filter it by.
    pub fn with_filter_text(mut self, filter_text: impl Into<String>) -> Self {
        self.filter_text = Some(filter_text.into());
        self
    }

    pub fn with_detail(mut self, detail: impl Into<String>) -> Self {
        self.detail = Some(detail.into());
        self
    }

    pub fn with_docs(mut self, documentation: impl Into<String>) -> Self {
        self.documentation = Some(documentation.into());
        self
    }
}

/// LSP `textDocument/signatureHelp` payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignatureHelp {
    pub signatures: Vec<SignatureInformation>,
    pub active_signature: u32,
    pub active_parameter: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SignatureInformation {
    pub label: String,
    pub documentation: Option<String>,
    pub parameters: Vec<ParameterInformation>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParameterInformation {
    pub label: String,
    pub documentation: Option<String>,
}

impl Diagnostic {
    pub fn error(code: impl Into<String>, message: impl Into<String>, range: Range) -> Self {
        Self {
            code: code.into(),
            severity: Severity::Error,
            message: message.into(),
            range,
            field_path: None,
            suggestion: None,
            object_uuid: None,
            object_type: None,
            undeclared: None,
        }
    }

    pub fn warning(code: impl Into<String>, message: impl Into<String>, range: Range) -> Self {
        Self {
            code: code.into(),
            severity: Severity::Warning,
            message: message.into(),
            range,
            field_path: None,
            suggestion: None,
            object_uuid: None,
            object_type: None,
            undeclared: None,
        }
    }

    /// A finding that is worth knowing and never wrong: an optional field
    /// left out, say. Hosts show it without counting it as a problem.
    pub fn information(code: impl Into<String>, message: impl Into<String>, range: Range) -> Self {
        Self {
            severity: Severity::Information,
            ..Self::warning(code, message, range)
        }
    }

    pub fn with_severity(mut self, severity: Severity) -> Self {
        self.severity = severity;
        self
    }

    pub fn with_field_path(mut self, path: Vec<String>) -> Self {
        self.field_path = Some(path);
        self
    }

    /// The finding with the dataset it says the workspace does not declare.
    #[must_use]
    pub fn with_undeclared(mut self, platform: platform::PlatformId, name: &str) -> Self {
        self.undeclared = Some(datasets::UndeclaredDataset {
            platform,
            name: name.to_owned(),
        });
        self
    }

    pub fn with_suggestion(mut self, suggestion: impl Into<String>) -> Self {
        self.suggestion = Some(suggestion.into());
        self
    }
}

pub mod catalog;
pub mod datasets;
pub mod duration;
pub mod escape;
pub mod falco;
pub mod ids;
pub mod json;
#[cfg(feature = "markdown")]
pub mod markdown;
pub mod mask;
pub mod node;
pub mod platform;
pub mod re2;
pub mod splunk_macros;
pub mod stitched;
pub mod suggest;
pub mod sysdig;
pub mod text;
pub mod text_bound;
pub mod tree;
pub mod yara;

/// Well-known diagnostic codes. Extra query diagnostics are allowed.
pub mod codes {
    /// What the `suggestion` of a code's finding is, which decides how a
    /// host words it (#1950).
    #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
    #[non_exhaustive]
    pub enum SuggestionKind {
        /// The name or text to write instead of what the finding covers: an
        /// unknown or deprecated name's replacement (`did you mean …?`).
        Replacement,
        /// The text a fix writes, or the next step (`try: …`).
        Step,
    }

    /// The kind a code declares with `suggests <Kind>`, or `None`.
    macro_rules! suggestion_kind {
        () => {
            None
        };
        ($kind:ident) => {
            Some(SuggestionKind::$kind)
        };
    }

    /// Whether a code declares `marks deprecated`.
    macro_rules! marks_deprecated {
        () => {
            false
        };
        (deprecated) => {
            true
        };
    }

    /// Declares every code once: its constant (with its doc comment), its
    /// entry in [`ALL`], its sentence in [`describe`] (#1960) and, for a
    /// code whose findings carry a suggestion, its [`suggestion_kind`]
    /// (`suggests Replacement` or `suggests Step`, #1950); a code whose
    /// findings cover something deprecated also says `marks deprecated`
    /// ([`marks_deprecated`]).
    ///
    /// The table below has one `// --- <language or area>` section each, and a new code goes at
    /// the end of its own section: two changes that add codes for different languages then touch
    /// different lines, so they never conflict (#2028). [`ALL`] lists the codes in that order.
    macro_rules! codes {
        ($($(#[$meta:meta])* $name:ident = $code:literal $(suggests $kind:ident)? $(marks $tag:ident)? => $text:literal;)*) => {
            $($(#[$meta])* pub const $name: &str = $code;)*

            /// Every code above, in declaration order.
            pub const ALL: &[&str] = &[$($name),*];

            /// One sentence on what a code means, for hosts that explain a
            /// diagnostic (`opentide explain <code>`). `None` for a code this
            /// engine does not emit.
            pub fn describe(code: &str) -> Option<&'static str> {
                match code {
                    $($code => Some($text),)*
                    _ => None,
                }
            }

            /// What the suggestion of a finding with `code` is, as the code
            /// declares it: a replacement name or the next step. `None` for
            /// a code that declares no kind.
            #[must_use]
            pub fn suggestion_kind(code: &str) -> Option<SuggestionKind> {
                match code {
                    $($code => suggestion_kind!($($kind)?),)*
                    _ => None,
                }
            }

            /// Whether a finding with `code` covers something deprecated,
            /// which an editor strikes through: the code declares it.
            #[must_use]
            pub fn marks_deprecated(code: &str) -> bool {
                match code {
                    $($code => marks_deprecated!($($tag)?),)*
                    _ => false,
                }
            }
        };
    }

    codes! {
        // --- Tide objects: the schema, the vocabularies, the references.
        SCHEMA_VALIDATION = "schema_validation"
            => "A Tide object does not match its schema: a required field is missing, or a value has the wrong shape.";
        VOCAB_UNKNOWN = "vocab_unknown" => "A value is not in the vocabulary its field draws from.";
        INVALID_UUID = "invalid_uuid" => "An object id is not a version 4 UUID (a rule's: not a UUID of a version from 1 to 8).";
        BINDING_REQUIRES_1_1 = "binding_requires_1_1"
            => "A signal binding (reuse) is written on an objective::1.0 document, which only takes definitions.";
        SIGNAL_ENTRY_MIXED = "signal_entry_mixed"
            => "An objective signal entry is both a binding and a definition, or neither.";
        SEARCH_LANGUAGE = "search_language"
            => "A response search sets `language` with a system other than `elastic`, or to a language Elastic searches do not have.";
        SELF_SIGNAL = "self_signal"
            => "An objective binds a signal (reuse) that its own signals define.";
        DUPLICATE_SIGNAL = "duplicate_signal"
            => "An objective binds the same signal more than once.";
        SIGNAL_TLP = "signal_tlp"
            => "An objective binds a signal whose owning objective is more restrictive (TLP) than it is.";
        DUPLICATE_ID = "duplicate_id" => "Two object files carry the same UUID.";
        INVALID_REF = "invalid_ref" => "A reference names an object the workspace does not have.";
        CHAINING_RELATION_UNKNOWN = "chaining_relation_unknown"
            => "A threat chaining relation is not in the chaining_relations vocabulary.";
        CHAINING_RELATION_DEPRECATED = "chaining_relation_deprecated" marks deprecated
            => "A threat chaining relation is a deprecated spelling that its schema revision still accepts (`preceeds` on threat::1.0).";
        DEPRECATED_FIELD = "deprecated_field" marks deprecated => "The field is deprecated in its schema revision.";
        // The Sysdig Falco definitions, the `[[macros]]` and `[[lists]]` of
        // `platforms/sysdig.toml` (sysdig-1.1 1.13; sysdig-falco-1.0 rev. 3).
        FALCO_DEFINITION_NAME = "falco_definition_name"
            => "A Falco macro's or list's name is not `[A-Za-z_][A-Za-z0-9_]*`, or is a Falco operator or keyword.";
        SYSDIG_FALCO_CONFIG = "sysdig_falco_config"
            => "A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has a shape the entry does not allow: an unknown key, a missing or mistyped `name`, `tenants`, `condition` or `items`, an empty `tenants`, a macro with `items`, a list with `condition`, or an appended list with no items.";
        SYSDIG_FALCO_TENANT = "sysdig_falco_tenant"
            => "A `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` names a tenant that no `[[tenants]]` table of the file configures.";
        SYSDIG_FALCO_DUPLICATE = "sysdig_falco_duplicate"
            => "Two enabled `[[macros]]` or `[[lists]]` entries of `platforms/sysdig.toml` share a kind, name, append and tenant: a name has one base and one append per tenant, and a variant for another tenant lists that tenant only.";
        FALCO_DEFINITION_CYCLE = "falco_definition_cycle"
            => "On a Sysdig tenant, the `[[macros]]` and `[[lists]]` entries of `platforms/sysdig.toml` name each other in a cycle (macros through their conditions, lists through their items), so no order deploys them.";
        SYSDIG_FALCO_BASE_MISSING = "sysdig_falco_base_missing"
            => "An appending `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has no base on its tenant: no enabled entry of the name, and neither the tenant's snapshot nor (without a snapshot) the Falco defaults define it, so Sysdig refuses the append.";
        SYSDIG_FALCO_NAME_TAKEN = "sysdig_falco_name_taken"
            => "A base `[[macros]]` or `[[lists]]` entry of `platforms/sysdig.toml` has a name its tenant already defines with another base (Sysdig's own, or one the tenant's state file does not record), so Sysdig refuses a second base of the name.";
        SYSDIG_FALCO_NOT_DEPLOYED = "sysdig_falco_not_deployed"
            => "A rule names a macro or list that `platforms/sysdig.toml` defines for other tenants but not for one the rule reaches (and that tenant's snapshot or the Falco defaults lack), so the name is undefined there.";
        SYSDIG_FALCO_FILE_MOVED = "sysdig_falco_file_moved"
            => "The workspace still has `platforms/sysdig-falco.toml`, which opentide no longer reads: its `[[macros]]` and `[[lists]]` belong in `platforms/sysdig.toml`, and deploy sends nothing for Sysdig while the file stands.";
        // Splunk search macros, the `[[macros]]` of `platforms/splunk.toml`
        // and the backtick calls of a Splunk rule's search (splunk-macros-1.0).
        SPLUNK_MACRO_CONFIG = "splunk_macro_config"
            => "A `[[macros]]` entry of `platforms/splunk.toml` has a shape the entry does not allow: an unknown key, a missing or mistyped `name`, `definition` or `tenants`, a blank `definition` or `app`, an empty `tenants`, a `sharing` other than `app` or `global`, or an `errormsg` without a `validation`.";
        SPLUNK_MACRO_TENANT = "splunk_macro_tenant"
            => "A `[[macros]]` entry of `platforms/splunk.toml` names a tenant that no `[[tenants]]` table of the file configures.";
        SPLUNK_MACRO_NAME = "splunk_macro_name"
            => "A Splunk macro's name is not `[A-Za-z0-9_-]+`: no argument count, no space, no backtick.";
        SPLUNK_MACRO_ARGS = "splunk_macro_args"
            => "A Splunk macro's argument name is not `[A-Za-z0-9_-]+`, or appears twice.";
        SPLUNK_MACRO_DUPLICATE = "splunk_macro_duplicate"
            => "Two enabled `[[macros]]` entries of `platforms/splunk.toml` share a name, an argument count and an app on a tenant, or two global ones share a name and an argument count.";
        SPLUNK_MACRO_CYCLE = "splunk_macro_cycle"
            => "Splunk macros call each other in a cycle: the `[[macros]]` entries of `platforms/splunk.toml` on a tenant, or the expansion of a rule's call.";
        SPLUNK_MACRO_DEFINITION = "splunk_macro_definition"
            => "A Splunk macro's definition (a search fragment, or an eval expression with `iseval`) or its `validation` does not parse on its own.";
        SPLUNK_MACRO_CALL = "splunk_macro_call"
            => "A backtick call in a Splunk search is not `name` or `name(arguments)`: a backtick never closed, an empty argument, or unbalanced parentheses or quotes.";
        SPLUNK_MACRO_UNKNOWN = "splunk_macro_unknown"
            => "A Splunk search calls a macro that neither `platforms/splunk.toml`, nor the tenant's snapshot, nor (without a snapshot) the bundled catalogue defines for a tenant the rule deploys to.";
        SPLUNK_MACRO_ARITY = "splunk_macro_arity"
            => "A Splunk search calls a macro with an argument count no macro of that name the search can see takes.";
        SPLUNK_MACRO_NOT_DEPLOYED = "splunk_macro_not_deployed"
            => "A Splunk search calls a macro that `platforms/splunk.toml` defines for other tenants but not for one the rule deploys to.";
        SPLUNK_MACRO_NOT_VISIBLE = "splunk_macro_not_visible"
            => "A Splunk search calls a macro that is shared only in another app of the tenant, so the rule's saved search cannot see it.";
        SPLUNK_MACRO_DEPTH = "splunk_macro_depth"
            => "The expansion of a Splunk search's macro call nests deeper than 16 macros, or grows past the search's budget of 10000 expanded calls or 1048576 added bytes.";
        SPLUNK_MACRO_EXPANSION = "splunk_macro_expansion"
            => "A Splunk search does not parse with its macro calls expanded: the SPL engine's error falls in what a call expands to, and is reported at the call.";
        // A tenant's `[tenants.backtest]` table (specifications `backtest` 1.0).
        BACKTEST_UNKNOWN_KEY = "backtest_unknown_key"
            => "A tenant's `[tenants.backtest]` table has a key it does not take (a setting of the tenant such as `url`, another platform's credential key, or `native_jobs` on a platform that is not Datadog), or `backtest.toml` has a table or key the budget file does not have.";
        BACKTEST_INVALID_VALUE = "backtest_invalid_value"
            => "A tenant's `[tenants.backtest]` value is of the wrong type (a `native_jobs` that is not a boolean, a credential written as a literal secret instead of a `$NAME` placeholder), or `backtest.toml` is not valid TOML or has a value of the wrong type or out of range: a level, a duration, a number, a date, a rule UUID, an empty or blank name, reason or owner.";

        // --- a platform file's `[[tenants]]` names.
        TENANT_DUPLICATE_NAME = "tenant_duplicate_name"
            => "Two `[[tenants]]` of one platform file have the same `name`.";
        TENANT_NAME_PADDED = "tenant_name_padded"
            => "A tenant `name` has white space at the start or the end.";
        // --- backtest.toml, decided from the file alone (its `backtest_unknown_key`
        // and `backtest_invalid_value` are the codes above).
        BACKTEST_MISSING_KEY = "backtest_missing_key"
            => "A `[[overrides]]` entry of `backtest.toml` has no `name` or `conditions`, or a `[[exceptions]]` entry has no `name` or `rule`.";
        BACKTEST_EMPTY_CONDITIONS = "backtest_empty_conditions"
            => "A `[[overrides]]` entry of `backtest.toml` has empty `conditions` (or an empty list in it), or sets no budget key.";
        BACKTEST_DUPLICATE_NAME = "backtest_duplicate_name"
            => "Two `[[overrides]]` entries, or two `[[exceptions]]` entries, of one `backtest.toml` have the same `name`.";
        BACKTEST_EXCEPTION_INCOMPLETE = "backtest_exception_incomplete"
            => "A `[[exceptions]]` entry of `backtest.toml` has no `reason`, `owner` or `expires`, or sets no budget key.";
        BACKTEST_EXCEPTION_TOO_LONG = "backtest_exception_too_long"
            => "A `[[exceptions]]` entry's `expires` of `backtest.toml` is more than `max_exception_days` after today (UTC).";
        BACKTEST_EXCEPTION_EXPIRED = "backtest_exception_expired"
            => "A `[[exceptions]]` entry's `expires` of `backtest.toml` is before today (UTC): the exception no longer applies.";

        // --- backtest.toml, decided against the workspace's catalogue and tenants.
        BACKTEST_UNKNOWN_SELECTOR = "backtest_unknown_selector"
            => "A `[[overrides]]` entry's `conditions` in `backtest.toml` names a platform, tenant, status or severity that does not exist (severities are `Informational`, `Low`, `Medium`, `High` and `Critical`, exact case).";
        BACKTEST_PEAK_BELOW_MEAN = "backtest_peak_below_mean"
            => "A budget of `backtest.toml`, resolved for some rule and tenant of the catalogue, has a `daily_peak` below its `daily_mean`: an override or an exception raised one without the other.";
        BACKTEST_EXCEPTION_OVERLAP = "backtest_exception_overlap"
            => "Two `[[exceptions]]` entries of `backtest.toml` for one rule both list a tenant, or both list none, so which budget applies is not decided.";
        BACKTEST_EXCEPTION_STALE = "backtest_exception_stale"
            => "A `[[exceptions]]` entry of `backtest.toml` names a rule the catalogue does not have, or a tenant the rule does not deploy to: it applies to nothing, so a change that deletes the rule or the tenant is never blocked by it.";

        // --- A query, whatever its language.
        // A query on its own at the `rule` position names no platform (#1993).
        QUERY_POSITION_NEEDS_PLATFORM = "query_position_needs_platform"
            => "A query on its own is to be checked as a rule's query, but no platform says whose rule block it is.";
        /// A `//` comment in a query that YAML folds into one line, so the
        /// comment swallows the lines after it.
        QUERY_FOLDED_COMMENT = "query_folded_comment"
            => "A `//` comment in a query that YAML folds into one line comments out the lines after it.";

        // --- KQL (Kusto), Microsoft Sentinel and Defender queries.
        KQL_CONTROL_COMMAND_UNSUPPORTED = "kql_control_command_unsupported"
            => "A KQL control command (.show, .create, ...) is not a detection query; rules cannot run it.";
        KQL_UNKNOWN_OPERATOR = "kql_unknown_operator" suggests Replacement
            => "The KQL tabular operator is not one Kusto knows.";
        KQL_UNKNOWN_FUNCTION = "kql_unknown_function" suggests Replacement
            => "The KQL function is not in the Kusto function catalog.";
        KQL_DEPRECATED_FUNCTION = "kql_deprecated_function" suggests Replacement marks deprecated
            => "The KQL function is a deprecated alias; Microsoft Learn names its replacement.";
        KQL_FUNCTION_UNAVAILABLE = "kql_function_unavailable"
            => "The KQL function is another dialect's: a Microsoft Defender advanced hunting function in a Microsoft Sentinel query.";
        KQL_DEPRECATED_OPERATOR = "kql_deprecated_operator" suggests Step marks deprecated
            => "The KQL scalar operator is a legacy spelling (containscs); use the current name (contains_cs).";
        KQL_UNKNOWN_TABLE = "kql_unknown_table" suggests Replacement
            => "The table is neither one the engine knows for the platform nor one the workspace declares in visibility.toml: a warning under Sentinel, whose workspaces hold tables no catalog lists; an error under Defender's advanced hunting schema. Declaring it in visibility.toml makes it known.";
        KQL_TABLE_MISSPELT = "kql_table_misspelt" suggests Replacement
            => "A KQL table is not one the engine knows or the workspace declares, but is a near miss of one that is (one edit for a name of up to seven characters, two for a longer one, and not a custom `_CL` table): most likely a typo.";
        KQL_RENDER_NOT_VALID = "kql_render_not_valid"
            => "render draws a chart; it has no effect in a detection rule.";
        KQL_PARSE_ERROR = "kql_parse_error" => "The KQL query does not parse.";
        KQL_WHERE_NOT_FIRST = "kql_where_not_first"
            => "A filter comes after a more expensive operator; filtering first scans fewer rows.";
        KQL_UNSCOPED_SEARCH = "kql_unscoped_search"
            => "search without a table scans every table in the workspace.";
        KQL_UNSCOPED_UNION = "kql_unscoped_union"
            => "union * or an unscoped union reads every table.";
        KQL_WILDCARD_TABLE = "kql_wildcard_table"
            => "A wildcard table name reads every matching table.";
        KQL_JOIN_SUMMARIZE_BEFORE_PROJECT = "kql_join_summarize_before_project"
            => "A `join` runs while the pipeline it sits in still carries every column, and a later `project` would have narrowed it.";
        // A Microsoft Sentinel analytics rule's query (ADR 0015 §5.1, #1915).
        KQL_RULE_SEARCH_STAR = "kql_rule_search_star"
            => "A Microsoft Sentinel analytics rule's query contains `search *`, which Microsoft does not allow in a scheduled rule.";
        KQL_RULE_UNION_STAR = "kql_rule_union_star"
            => "A Microsoft Sentinel analytics rule's query contains `union *`, which Microsoft does not allow in a scheduled rule.";
        KQL_RULE_TOO_LONG = "kql_rule_too_long"
            => "A Microsoft Sentinel analytics rule's query is longer than the 10,000 characters Microsoft allows.";
        // Dataset knowledge (#110): known schemas, then visibility.toml, then warn.
        KQL_TABLE_NOT_DECLARED = "kql_table_not_declared"
            => "The engine knows the table, but the workspace, which declares its tables for the platform in visibility.toml, does not declare it.";
        KQL_UNKNOWN_COLUMN = "kql_unknown_column" suggests Replacement
            => "The column is not in the documented schema of the table or ASIM parser it comes from, or in the columns visibility.toml declares for the table.";
        KQL_TYPE_MISMATCH = "kql_type_mismatch"
            => "The operator cannot apply to the column's documented or declared type.";
        KQL_UNKNOWN_VALUE = "kql_unknown_value" suggests Replacement
            => "A string compared with an ASIM column that has enumerated values is not one of them.";
        KQL_ASIM_PARAMETER = "kql_asim_parameter" suggests Replacement
            => "An ASIM parser is called with a misspelling of one of its parameters, or with a value of the wrong type.";

        // --- SPL (Splunk).
        SPL_UNKNOWN_COMMAND = "spl_unknown_command" suggests Replacement
            => "The SPL command is not in the Splunk Search Reference or a catalogued app such as MLTK: a warning, since an app on the search head can add commands, or an error when the name is one edit from a known command or a subsearch starts with search terms.";
        SPL_PARSE_ERROR = "spl_parse_error" => "The SPL search does not parse.";
        SPL_TYPE_MISMATCH = "spl_type_mismatch"
            => "An eval or where expression with a value of the wrong type, which Splunk refuses.";
        SPL_FUNCTION_ARGUMENTS = "spl_function_arguments"
            => "An eval function with too few or too many arguments, which Splunk refuses.";
        SPL_COMMAND_ARGUMENTS = "spl_command_arguments"
            => "An argument of a command that Splunk refuses, such as a field listed twice.";
        SPL_UNKNOWN_FUNCTION = "spl_unknown_function" suggests Replacement
            => "A function Splunk's eval and where do not have.";
        SPL_WILDCARD = "spl_wildcard"
            => "A leading or mid-token wildcard in a base search that nothing else narrows (no index, sourcetype, source, host, TERM() or macro) cannot use the index and scans every event.";
        SPL_LEADING_NOT = "spl_leading_not"
            => "A base search that starts with NOT scans every event before excluding any.";
        SPL_SUBSEARCH_TRUNCATION = "spl_subsearch_truncation"
            => "A subsearch is silently truncated at its result or time limit.";
        /// `==`, `<>`, `=>`, `=<`, `!~` or `=~` in a search clause.
        SPL_SEARCH_OPERATOR = "spl_search_operator" suggests Step
            => "A search clause compares with an operator search does not have (`==`, `<>`, `=>`, `=<`, `!~`): Splunk accepts it but the comparison never matches, or `=~`, which compares with a value that starts with `~`.";
        /// A command Splunk parses with no arguments, where it does nothing,
        /// returns no results or fails at run time.
        SPL_EMPTY_COMMAND = "spl_empty_command"
            => "A command with no arguments: Splunk runs it, but it does nothing, returns no results, or fails at run time.";
        /// A trailing `|` with no command, which Splunk ignores.
        SPL_EMPTY_STAGE = "spl_empty_stage" => "A trailing | with no command; Splunk ignores it.";
        /// The query starts with a command name but no `|`, so Splunk searches
        /// for the word.
        SPL_COMMAND_WITHOUT_PIPE = "spl_command_without_pipe" suggests Step
            => "The query starts with a command name but no |, so Splunk searches for the word instead of running the command.";
        SPL_UNKNOWN_DATAMODEL = "spl_unknown_datamodel" suggests Replacement
            => "The CIM data model or dataset is not one Splunk CIM defines.";
        SPL_UNKNOWN_DATAMODEL_FIELD = "spl_unknown_datamodel_field" suggests Replacement
            => "The field is not in the CIM data model the search reads.";
        SPL_DATAMODEL_VALUE = "spl_datamodel_value" suggests Replacement
            => "The value is not one the CIM data model lists for the field (a hint: add-ons emit others).";
        SPL_DATASET_NOT_DECLARED = "spl_dataset_not_declared"
            => "The sourcetype is not one the workspace's Splunk log sources name in visibility.toml.";

        // --- ES|QL.
        ESQL_PARSE_ERROR = "esql_parse_error" suggests Step => "The ES|QL query does not parse.";
        ESQL_UNKNOWN_COMMAND = "esql_unknown_command" suggests Replacement
            => "The ES|QL command is not one Elasticsearch knows.";
        ESQL_UNKNOWN_FUNCTION = "esql_unknown_function" suggests Replacement
            => "The ES|QL function is not in the Elasticsearch function catalog.";
        ESQL_UNAVAILABLE = "esql_unavailable" suggests Step
            => "The command, function or form is missing or in preview on a targeted stack version.";
        ESQL_METADATA_ID = "esql_metadata_id" suggests Step
            => "A non-aggregating ES|QL rule query has no METADATA _id, so alerts cannot be deduplicated.";
        /// `::type` names no Elasticsearch release can cast to.
        ESQL_UNKNOWN_TYPE = "esql_unknown_type" suggests Replacement
            => "The ::type cast names a type no Elasticsearch release can cast to.";
        ESQL_GROUP_BY_COLUMN = "esql_group_by_column"
            => "A suppression group_by field is not a column the ES|QL query returns.";
        ESQL_PATTERN = "esql_pattern"
            => "A LIKE or RLIKE pattern escapes or matches differently than it reads.";
        ESQL_EXPRESSION_DEPTH = "esql_expression_depth"
            => "The expression nests deeper than Elasticsearch accepts.";

        // --- EQL.
        EQL_PARSE_ERROR = "eql_parse_error" => "The EQL query does not parse.";
        EQL_UNKNOWN_FUNCTION = "eql_unknown_function" suggests Replacement
            => "The EQL function is not in the Elasticsearch function catalog.";
        EQL_UNSUPPORTED = "eql_unsupported"
            => "Elasticsearch EQL does not support this construct (pipes, relationships, ...).";
        EQL_MAXSPAN_UNIT = "eql_maxspan_unit" suggests Step
            => "A sequence maxspan uses a unit Elasticsearch does not accept.";
        EQL_MAXSPAN_WINDOW = "eql_maxspan_window"
            => "A sequence maxspan is longer than the rule's interval plus lookback, so the rule cannot see whole sequences.";
        EQL_MAXSPAN_LOOKBACK = "eql_maxspan_lookback"
            => "A sequence maxspan is longer than the rule's lookback.";
        EQL_FUNCTION_ARITY = "eql_function_arity"
            => "An EQL function is called with the wrong number of arguments.";
        EQL_CASE_SENSITIVE = "eql_case_sensitive" suggests Step
            => "The comparison is case-sensitive; the case-insensitive form may be meant.";
        EQL_LITERAL_WILDCARD = "eql_literal_wildcard" suggests Step
            => "A wildcard character is compared literally; use : or like for a pattern.";
        EQL_NESTED_COMMENT = "eql_nested_comment"
            => "Elasticsearch nests /* */ comments; the comment ends later than it looks.";
        EQL_EXPRESSION_DEPTH = "eql_expression_depth"
            => "The expression nests deeper than Elasticsearch accepts.";
        EQL_ARGUMENT_TYPE = "eql_argument_type"
            => "A literal has a type the EQL verifier rejects in this position.";
        EQL_FIELD_COMPARISON = "eql_field_comparison"
            => "Both sides of a comparison read fields, which EQL does not support.";
        EQL_RUNS_IGNORED = "eql_runs_ignored"
            => "A decimal runs count is truncated by Elasticsearch.";
        EQL_UNTIL_TERM = "eql_until_term"
            => "runs or a missing-event term ![ ] is not allowed on until.";
        EQL_REGEX = "eql_regex" => "The regular expression trips a Lucene RegExp pitfall.";
        EQL_MAXSPAN_MISSING = "eql_maxspan_missing"
            => "A sequence has no maxspan, so partial sequences are held until they expire.";
        EQL_NOT_BOOLEAN = "eql_not_boolean" => "A string or number literal is used as a condition.";

        // --- Kibana KQL (kuery).
        KUERY_PARSE_ERROR = "kuery_parse_error" suggests Step
            => "The Kibana KQL (kuery) query does not parse.";
        KUERY_LUCENE_SYNTAX = "kuery_lucene_syntax"
            => "Lucene syntax inside a Kibana KQL (kuery) query.";
        KUERY_ESCAPE = "kuery_escape" suggests Step
            => "A character needs escaping in Kibana KQL (kuery).";
        KUERY_QUOTED_WILDCARD = "kuery_quoted_wildcard"
            => "A wildcard inside quotes is a literal * in Kibana KQL (kuery).";
        KUERY_QUESTION_MARK = "kuery_question_mark"
            => "? is a literal in Kibana KQL (kuery), not a single-character wildcard.";
        KUERY_FREE_TEXT = "kuery_free_text" => "A value with no field searches every field.";
        KUERY_LOOKS_LIKE_LUCENE = "kuery_looks_like_lucene"
            => "The query reads like Lucene; language: lucene may be meant.";
        KUERY_MIXED_OPERATORS = "kuery_mixed_operators"
            => "and and or mixed without parentheses in an ES|QL KQL() string, where Elasticsearch gives them the same precedence.";
        KUERY_RANGE_TYPE = "kuery_range_type" => "A range compares a value of the wrong type.";

        // --- Lucene.
        LUCENE_PARSE_ERROR = "lucene_parse_error" suggests Step => "The Lucene query does not parse.";
        LUCENE_LOWERCASE_OPERATOR = "lucene_lowercase_operator" suggests Step
            => "Lucene operators are upper case; lowercase and/or/not are search terms.";
        LUCENE_MIXED_OPERATORS = "lucene_mixed_operators"
            => "AND and OR mixed without parentheses do not bind as they read.";
        LUCENE_ESCAPE = "lucene_escape" suggests Step => "A character needs escaping in Lucene.";
        LUCENE_KUERY_SYNTAX = "lucene_kuery_syntax"
            => "Kibana KQL (kuery) syntax inside a Lucene query.";
        LUCENE_REGEXP = "lucene_regexp"
            => "The /regexp/ body is rejected by, or too costly for, Lucene's RegExp.";
        LUCENE_FUZZY = "lucene_fuzzy"
            => "Elasticsearch accepts only 0, 1, 2 or AUTO as a fuzziness.";
        LUCENE_RANGE_OPERATOR = "lucene_range_operator" suggests Step
            => "f:> 10 searches f for the text >; the value must follow the operator.";
        LUCENE_UNESCAPED_SLASH = "lucene_unescaped_slash"
            => "An unescaped / starts a regular expression.";
        LUCENE_BARE_TERM = "lucene_bare_term" => "A term with no field searches every field.";
        LUCENE_LOOKS_LIKE_KUERY = "lucene_looks_like_kuery"
            => "The query reads like Kibana KQL (kuery); language: kuery may be meant.";
        LUCENE_ELASTICSEARCH_ONLY = "lucene_elasticsearch_only"
            => "The syntax works in Elasticsearch but not in Carbon Black Cloud.";

        // --- The Graylog dialect of Lucene.
        // The Graylog dialect of Lucene (graylog-1.0, "Query diagnostics").
        GRAYLOG_LEADING_WILDCARD = "graylog_leading_wildcard"
            => "A Graylog query term starts with `*` or `?`: Graylog refuses leading wildcards unless the server allows them; a regex with a leading `.*` is the portable form.";
        GRAYLOG_REGEX_UNSUPPORTED = "graylog_regex_unsupported"
            => "A Graylog regex uses an inline flag, a `(?…)` group, `\\b`, `\\B`, a lookaround, or a backreference, which Lucene's regex engine does not have: Graylog matches nothing or rejects the query.";
        GRAYLOG_REGEX_OPERATOR = "graylog_regex_operator"
            => "A Graylog regex holds an unescaped `#`, `&`, `@`, `~`, `<`, or `>`, which Lucene reads as a regex operator, not the character.";
        GRAYLOG_REGEX_QUOTE = "graylog_regex_quote"
            => "A Graylog regex holds an unescaped `\"`, which Lucene reads as a quoted literal, not the character: escape it as `\\\"`.";
        GRAYLOG_OPEN_RANGE = "graylog_open_range"
            => "A Graylog range has `*` as a bound (`[1 TO *]`, `{* TO 5}`). Graylog's query validator refuses it, so deploy cannot save the definition: write `field:>=1` or `field:<5`.";
        GRAYLOG_DOUBLE_BACKSLASH = "graylog_double_backslash"
            => "A Graylog query holds four backslashes in a row: `\\\\` is already one literal backslash, so `\\\\\\\\` matches two.";
        GRAYLOG_ANALYZED_FIELD = "graylog_analyzed_field"
            => "A regex, wildcard, or range applies to an analysed Graylog field (`message`, `full_message`, or a Graylog Schema `text/standard` field), so it matches single lower-cased tokens, never the whole value.";
        GRAYLOG_SCHEMA_FIELD = "graylog_schema_field" suggests Replacement
            => "A field in a Graylog query is a near miss of a Graylog Schema field (the model Graylog Illuminate normalises to), so it likely misspells it and matches nothing; a field the schema lacks is custom and passes.";
        // Graylog block codes (graylog-1.0, Constraints and Advisories), as
        // opentide names them.
        GRAYLOG_QUERY_BLANK = "graylog_query_blank"
            => "A Graylog block's `query` is missing or blank.";
        GRAYLOG_LIST_SHAPE = "graylog_list_shape"
            => "A Graylog list field is not one string or a list of distinct non-blank strings.";
        GRAYLOG_SCHEDULE = "graylog_schedule"
            => "A Graylog `schedule` sets both `every` and `cron`, a duration that is not greater than zero, a cron that is not a 6- or 7-field Quartz expression, an unknown time zone, or `cron` without `window`.";
        GRAYLOG_EVENT_LIMIT = "graylog_event_limit"
            => "A Graylog `event_limit` is not an integer from 1 to 1,000, or is set on an aggregation.";
        GRAYLOG_AGGREGATION = "graylog_aggregation"
            => "A Graylog `aggregation.condition` is missing, does not parse under the condition grammar, or calls a function with the wrong arguments.";
        GRAYLOG_EVENT_FIELD = "graylog_event_field"
            => "A Graylog event field name is not `[A-Za-z0-9_.@-]+`, or its value is not a field name, a `${…}` template, `{template}`, or `{lookup}`.";
        GRAYLOG_EVENT_KEY = "graylog_event_key"
            => "A Graylog `event_key` item is not an `event_fields` name.";
        GRAYLOG_PRIORITY = "graylog_priority"
            => "A Graylog `priority` is not `Informational`, `Low`, `Medium`, `High`, or `Critical`.";
        GRAYLOG_FIELD_NAME = "graylog_field_name"
            => "A Graylog `aggregation.group_by` item is not a field name (`[A-Za-z0-9_.@-]+`).";
        GRAYLOG_OVERLAPPING_WINDOW = "graylog_overlapping_window"
            => "A Graylog filter searches a `window` longer than it runs `every`, so each message alerts once per overlapping run.";
        GRAYLOG_ALL_STREAMS = "graylog_all_streams"
            => "A Graylog definition names no stream, so it searches every stream the token's user can read.";

        // --- Elastic rule blocks, and the ECS fields of its queries.
        // elastic-1.0 Advisories on the block itself (specifications#57).
        LOOKBACK_ZERO = "lookback_zero"
            => "The Elastic rule's lookback is zero, so events that arrive late are missed.";
        LOOKBACK_LONG = "lookback_long"
            => "The Elastic rule's lookback exceeds an hour; it is added to the interval, not the whole window.";
        THRESHOLD_LOOKBACK = "threshold_lookback"
            => "A threshold rule's lookback exceeds its interval, so windows overlap and alerts repeat.";
        RISK_BAND = "risk_band" => "The risk score is outside the band of the rule's severity.";
        TECHNIQUE_NOT_ENTERPRISE = "technique_not_enterprise"
            => "The ATT&CK technique is not in the Enterprise matrix that Elastic maps.";
        ECS_TYPE_MISMATCH = "ecs_type_mismatch"
            => "The operation cannot apply to the field's type, from ECS or from the columns visibility.toml declares for the index.";
        ECS_UNKNOWN_FIELD = "ecs_unknown_field" suggests Replacement
            => "The field is not in the Elastic Common Schema, on indices that use it, nor declared for the index in visibility.toml; ECS allows custom fields.";
        ECS_UNKNOWN_VALUE = "ecs_unknown_value" suggests Replacement
            => "The value is a near miss of one the Elastic Common Schema allows for the field, such as `event.category`, on indices that use it.";
        ECS_UNEXPECTED_EVENT_TYPE = "ecs_unexpected_event_type"
            => "The `event.type` value is not one the Elastic Common Schema expects for the `event.category` the same query selects.";
        ELASTIC_DATASET_NOT_DECLARED = "elastic_dataset_not_declared"
            => "The index pattern is not one the workspace's elastic log sources name, or cover, in visibility.toml.";

        // --- Carbon Black Cloud.
        /// A Carbon Black Cloud query field one edit or two from a catalog field
        /// (#162).
        CBC_UNKNOWN_FIELD = "cbc_unknown_field" suggests Replacement
            => "A field in a Carbon Black Cloud query is a near miss of a process search field.";

        // --- Configuration files.
        /// The host's configuration checker failed on a configuration file.
        CONFIG_CHECK_FAILED = "config_check_failed"
            => "opentide could not check this configuration file; the message says why. Its other findings are missing.";

        // --- Falco and Sysdig.
        // Falco conditions (sysdig-1.0, "Falco language").
        FALCO_PARSE_ERROR = "falco_parse_error" => "The Falco condition does not parse.";
        FALCO_UNKNOWN_FIELD = "falco_unknown_field" suggests Replacement
            => "The field is not one Falco or its plugins define for the rule's event source; in a Sysdig rule, not one Sysdig serves for the block's source. A warning where Sysdig runs no field validator for the source (`azure_platformlogs`).";
        FALCO_UNKNOWN_MACRO = "falco_unknown_macro" suggests Replacement
            => "The name is not a macro of the block or of the Falco default rules; the tenant may define it, as Sysdig does for its managed macros. With a committed Sysdig snapshot (`opentide sync sysdig`) the name must be a macro of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.";
        FALCO_UNKNOWN_LIST = "falco_unknown_list"
            => "The name after a list operator, without parentheses, is not a list of the block or of the Falco default rules, so it is compared as a single value. With a committed Sysdig snapshot (`opentide sync sysdig`) a list name, bare or inside parentheses, must be a list of the block or of each tenant's snapshot, and one a tenant lacks is an error that names it.";
        FALCO_MISPLACED_LIST = "falco_misplaced_list"
            => "A list is used where its expansion breaks the condition: as a macro, or as a single value; a list belongs inside a value list, `in (name)`.";
        FALCO_FIELD_ARGUMENT = "falco_field_argument"
            => "A known Falco field is used with an argument it refuses, or without one it requires (libsinsp's field rules: `proc.aname[N]` takes an index, `evt.arg.NAME` an event argument).";
        FALCO_OPERATOR_TYPE = "falco_operator_type"
            => "The operator does not apply to the field's type (libsinsp `flt_is_comparable`); Falco refuses to load the rule.";
        FALCO_VALUE_TYPE = "falco_value_type"
            => "The value cannot be parsed as the field's type (a number, `true` or `false`, an IP address or network, a hex string for `bcontains`); Falco refuses to load the rule.";
        FALCO_TRANSFORMER = "falco_transformer"
            => "A field transformer cannot apply here: the field's type, a field that refuses transformers, or the arguments of `join`, `concat`, or `getopt`.";
        FALCO_RHS_FIELD = "falco_rhs_field"
            => "A field cannot be compared with another field here (`val(...)` or a transformer on the right): not with `pmatch` or `regex`, not on networks, not on fields that refuse it, and only between fields of the same type.";
        FALCO_INVALID_REGEX = "falco_invalid_regex" => "The `regex` pattern does not compile.";
        FALCO_REGEX_SIMPLE = "falco_regex_simple"
            => "A `regex` check a plain operator (`=`, `contains`, `startswith`, `endswith`) could make, which libsinsp warns about: regex is the slowest check.";
        FALCO_FIELD_AS_VALUE = "falco_field_as_value"
            => "A constant value that is a field name: compare with `val(field)` to read the field.";
        FALCO_TRANSFORMER_AS_VALUE = "falco_transformer_as_value"
            => "A constant value that looks like a transformer call, compared as text.";
        FALCO_DEPRECATED_FIELD = "falco_deprecated_field" marks deprecated
            => "A field Falco deprecates (`evt.dir`, `evt.latency`): it no longer carries the value it used to.";
        FALCO_UNSAFE_NA_CHECK = "falco_unsafe_na_check"
            => "A `ka.` or `jevt.` field compared with `<NA>`, which Falco warns about: the field may hold that text.";
        FALCO_NO_EVTTYPE = "falco_no_evttype"
            => "The rule cannot be narrowed to a few event types (`evt.type`), so it runs on every event; Falco and Sysdig warn about the performance penalty.";
        FALCO_OUTPUT_SYNTAX = "falco_output_syntax"
            => "The output template does not format: a `%` at the end, a length with no field, or a token that is no field or transformer.";
        FALCO_NEWER_SYNTAX = "falco_newer_syntax"
            => "Syntax that only recent libsinsp releases parse (operator modifiers, `join`, `concat`, `getopt`, transformer arguments); an older Falco or Sysdig agent refuses the rule.";
        FALCO_MODIFIER_UNSUPPORTED = "falco_modifier_unsupported"
            => "An operator modifier (`anyof`, `allof`, `oneof`) in a Sysdig rule: none of Sysdig's validators parses one, so Sysdig refuses the rule. Write `in (...)`, or expand the comparison with `or` or `and`.";
        FALCO_EXCEPTION = "falco_exception"
            => "A rule exception Falco refuses: comparison operators, field and value counts, or a value the field's type cannot hold.";
        FALCO_UNKNOWN_EVENT = "falco_unknown_event" suggests Replacement
            => "The event type is not in the driver's event table nor a syscall name; libsinsp refuses it.";
        FALCO_UNKNOWN_SOURCE = "falco_unknown_source"
            => "Reserved: an event source the engine had no field catalogue for. No longer reported, since every source a Sysdig custom rule may name has one; an unknown source is `sysdig_source_unknown`.";
        FALCO_APPEND_CONDITION = "falco_append_condition"
            => "A tuning's condition is appended to the tuned rule's condition and must start with `and` or `or`; a new rule's condition must not.";
        FALCO_UNKNOWN_RULE = "falco_unknown_rule" suggests Replacement
            => "A tuning (`append_to_rule`) names a rule the Falco default rules do not define: Falco refuses the append, and on Sysdig the tenant must have that rule.";
        FALCO_BARE_LIST_OPERAND = "falco_bare_list_operand" suggests Step
            => "In a Sysdig rule of source `k8s_audit`, `in`, `intersects` or `pmatch` takes a bare word or list name instead of a list in parentheses: libsinsp accepts it, but Sysdig's `k8s_audit` validator refuses the rule at deploy. Write `in (create)`.";
        // Sysdig block constraint codes (sysdig-1.0, Constraints), as opentide names them.
        SYSDIG_RULE_SHAPE = "sysdig_rule_shape"
            => "A Sysdig block is a new rule with a non-blank `condition`, or a tuning (`append_to_rule`) that appends a condition, exceptions, or both.";
        SYSDIG_TUNING_KEYS = "sysdig_tuning_keys"
            => "A tuning (`append_to_rule`) inherits `output`, `priority`, `policies`, `source`, and `name` from the rule it tunes, so it must not set them.";
        SYSDIG_PRIORITY = "sysdig_priority"
            => "`priority` is not one of Falco's eight priorities (or `INFO`), compared case-insensitively.";
        SYSDIG_SOURCE_UNKNOWN = "sysdig_source_unknown" suggests Replacement
            => "`source` is not an event source Sysdig runs (`awscloudtrail`, not the upstream plugin's `aws_cloudtrail`): Sysdig stores such a rule but never validates nor runs it.";
        SYSDIG_SOURCE_MANAGED_ONLY = "sysdig_source_managed_only"
            => "`source` is one only Sysdig-managed policies hold (`observation`): Sysdig refuses a custom rule of it.";
        SYSDIG_POLICY_ID = "sysdig_policy_id"
            => "An item of `policies` is not a Sysdig policy id (an integer of at least 1), or an id is named twice.";
        SYSDIG_POLICY_REQUIRED = "sysdig_policy_required"
            => "A new Sysdig rule joins no policy: `policies` is empty, or the block names none and the tenant lists no policy of the type its source joins (`syscall` joins `falco`, any other source its own name); Sysdig runs only the rules a policy holds.";
        SYSDIG_TENANT_POLICIES = "sysdig_tenant_policies"
            => "A Sysdig tenant's `policies` is not a flat list of `{ id, name, description }` tables (`[[tenants.setup.policies]]`) with distinct integer ids of at least 1, `name` and `description` strings; the table keyed by policy type of earlier releases is refused.";
        SYSDIG_POLICY_RENAMED = "sysdig_policy_renamed"
            => "The tenant's name for a Sysdig policy differs from the `name` the tenant setup gives it; the policy is still addressed by its id.";
        SYSDIG_EXCEPTION_SHAPE = "sysdig_exception_shape"
            => "An exception's fields, comps, and values do not have a shape Falco's rule loader accepts (`validate_exception_info`).";
        SYSDIG_DEFINITION_NAME = "sysdig_definition_name"
            => "A block macro or list name is not `[A-Za-z_][A-Za-z0-9_]*`, or is a Falco operator or keyword.";
        SYSDIG_DEFINITION_DUPLICATE = "sysdig_definition_duplicate"
            => "A name is defined more than once across the block's macros and lists.";
        SYSDIG_DEFINITION_ORDER = "sysdig_definition_order"
            => "A block macro uses itself or a macro defined after it: Falco gives a macro no view of itself or later macros, and refuses it as an undefined macro.";
        SYSDIG_LIST_IN_VALUE = "sysdig_list_in_value"
            => "A block list name appears in an exception value where Falco's expansion would not produce a value list.";
        SYSDIG_LIST_SELF_REFERENCE = "sysdig_list_self_reference"
            => "A block list names itself: Falco keeps the name as a literal item, which on Sysdig resolves against a tenant list of that name, not this one.";
        // The language server's checks of `policies` against the tenants'
        // snapshots (`opentide sync sysdig`, #3453): the editor's, not validate's.
        // `doctor --live`'s reads of a HarfangLab token's access (#4217).
        HARFANGLAB_WRITE_UNCONFIRMED = "harfanglab_write_unconfirmed"
            => "`doctor --live` could not confirm the HarfangLab API token may write Sigma rules or YARA files: the endpoint's OPTIONS answer lists no POST action, or answered another status.";
        HARFANGLAB_YARA_UNREADABLE = "harfanglab_yara_unreadable"
            => "`doctor --live` found the HarfangLab API token may not read YARA files: a deploy of YARA rules with it is refused.";
        HARFANGLAB_SOURCE_MISSING = "harfanglab_source_missing"
            => "`doctor --live` found a HarfangLab source key (`sigma_source_id`, `yara_source_id` or `source_id`) that names no source of its kind on the tenant: a deploy of that kind is refused.";
        HARFANGLAB_SOURCE_UNCHECKED = "harfanglab_source_unchecked"
            => "`doctor --live` could not check a HarfangLab source the tenant setup names: the tenant's answer neither showed it nor said it is missing.";
        SYSDIG_POLICY_MISSING = "sysdig_policy_missing"
            => "A desired Sysdig policy id is not on the tenant: deploy's preflight and `doctor --live` read the tenant, the editor a snapshot (`opentide sync sysdig`), which may predate the policy.";
        SYSDIG_POLICY_TYPE_MISMATCH = "sysdig_policy_type_mismatch"
            => "A desired Sysdig policy's type is not the policy type of the rule's source (`syscall` and `observation` join `falco`): Sysdig refuses the rule in that policy.";
        SYSDIG_POLICY_MANAGED = "sysdig_policy_managed"
            => "A policy is Sysdig-managed: Sysdig changes it with its own releases and does not take a custom rule into it.";
        // A desired policy switched off on the tenant (#3451's preflight and
        // doctor --live; the editor's snapshot check, #3453, reports it too).
        SYSDIG_POLICY_DISABLED = "sysdig_policy_disabled"
            => "A policy is disabled on a tenant: the rule deploys into it but raises no event there until the policy is enabled.";

        // --- Bitdefender GravityZone (YARA profile).
        // Bitdefender GravityZone block codes (bitdefender-1.0, Constraints and
        // Advisories), as opentide names them.
        BITDEFENDER_RULE_KIND = "bitdefender_rule_kind"
            => "A Bitdefender block sets exactly one of `detection` (a Basic rule) and `yara` (a YARA rule).";
        BITDEFENDER_TARGET = "bitdefender_target"
            => "`detection.target` is not a GravityZone detection target; the exclusion-only targets `flow` and `bitbucket repository` are refused.";
        BITDEFENDER_CRITERION_SHAPE = "bitdefender_criterion_shape"
            => "A criterion has a `field` and exactly one of `is`, `contains`, and `any`; `any` is a non-empty list, `is` and `contains` one value.";
        BITDEFENDER_CRITERION_FIELD = "bitdefender_criterion_field"
            => "The criterion's field is not a field of the rule's target in the GravityZone criteria catalogue (a warning for a target bitdefender-1.0 does not list).";
        BITDEFENDER_CRITERION_RELATION = "bitdefender_criterion_relation"
            => "The field does not take this relation: enumerated fields take `is` or `any` (some only `is`), and hashes take no `contains`.";
        BITDEFENDER_CRITERION_VALUE = "bitdefender_criterion_value"
            => "The value is not one of the field's enumerated values, or a port is not an integer from 0 to 65535.";
        BITDEFENDER_CRITERIA_COMBINATION = "bitdefender_criteria_combination"
            => "The criteria break a GravityZone pairing rule: EDR-only and XDR-only criteria mixed, a field without the field it needs, two incompatible fields, or `alert` beside an operation criterion.";
        BITDEFENDER_ACTION_SCOPE = "bitdefender_action_scope"
            => "An automatic action is unknown, has a value it does not take, or is not allowed for the rule's kind or target.";
        BITDEFENDER_TARGETS_SHAPE = "bitdefender_targets_shape"
            => "`targets` sets one of `endpoint_tags` and `companies`, as a non-empty list with no blank alias.";
        BITDEFENDER_SEVERITY = "bitdefender_severity"
            => "`severity` is not `Low`, `Medium`, or `High`.";
        BITDEFENDER_REGISTRY_FULL_HIVE = "bitdefender_registry_full_hive"
            => "A `Registry.Key` value starts with a full hive name: GravityZone accepts it, and the rule never triggers. Write `HKLM`, `HKCU`, `HKU`, `HKCR`, `HKCC`, or `HKLU`.";
        BITDEFENDER_CONTAINS_NO_WILDCARD = "bitdefender_contains_no_wildcard"
            => "A `contains` value has neither `*` nor `?`, so GravityZone matches it as written; the author most likely meant `*value*`.";
        BITDEFENDER_SEVERITY_COLLAPSED = "bitdefender_severity_collapsed"
            => "`response.alert_severity` is `Critical` or `Informational` and the block sets no `severity`: GravityZone has three levels, so it is sent as `High` or `Low`.";
        BITDEFENDER_YARA_ASCII = "bitdefender_yara_ascii"
            => "A Bitdefender YARA signature holds a character that is not ASCII.";
        BITDEFENDER_YARA_SIZE = "bitdefender_yara_size"
            => "A Bitdefender YARA signature is longer than 30,000 characters.";

        // --- CrowdStrike (CQL).

        // CrowdStrike Query Language (Falcon LogScale, Next-Gen SIEM).
        CQL_PARSE_ERROR = "cql_parse_error"
            => "The CrowdStrike Query Language (CQL) query does not parse.";
        CQL_UNKNOWN_FUNCTION = "cql_unknown_function" suggests Replacement
            => "No CQL function has this name; function names are matched without regard to case.";
        CQL_REMOVED_FUNCTION = "cql_removed_function" suggests Step
            => "The CQL function was removed from LogScale and Next-Gen SIEM no longer runs it.";
        CQL_DEPRECATED_FUNCTION = "cql_deprecated_function" marks deprecated
            => "CrowdStrike's reference marks the CQL function deprecated.";
        CQL_UNKNOWN_PARAMETER = "cql_unknown_parameter" suggests Replacement
            => "The CQL function has no parameter with this name.";
        CQL_DUPLICATE_PARAMETER = "cql_duplicate_parameter"
            => "A CQL function parameter is given more than once.";
        CQL_UNNAMED_ARGUMENT = "cql_unnamed_argument"
            => "A CQL function gets an argument without a name that it cannot take: a second one, or one when every parameter needs its name.";
        CQL_MISSING_PARAMETER = "cql_missing_parameter"
            => "A CQL function call leaves out a required parameter.";
        CQL_PARAMETER_VALUE = "cql_parameter_value"
            => "A literal CQL argument is not one of the parameter's allowed values, or is outside its bounds.";
        CQL_REGEX_FLAG = "cql_regex_flag"
            => "A CQL regex literal has a flag other than d, g, i, m or F.";
        CQL_STRING_ESCAPE = "cql_string_escape"
            => "A CQL string has an escape LogScale does not translate; it keeps the backslash and the character.";
        CQL_FREE_TEXT_AFTER_AGGREGATE = "cql_free_text_after_aggregate"
            => "A CQL free-text filter comes after the first aggregate function, which LogScale refuses since 1.190.";
        CQL_ASSIGNMENT_AS = "cql_assignment_as"
            => "A CQL assignment names the output field and the function's as= parameter names it again.";
        CQL_LINK_OUTSIDE_CORRELATE = "cql_link_outside_correlate"
            => "The CQL link operator <=> appears outside the queries of correlate(), the only place it links fields.";
        CQL_UNKNOWN_EVENT = "cql_unknown_event" suggests Replacement
            => "The #event_simpleName value is not a Falcon sensor event the engine knows.";
        CQL_UNKNOWN_FIELD = "cql_unknown_field" suggests Replacement
            => "A CQL field is a near miss of an ECS field, in a query for third-party data parsed to the CrowdStrike Parsing Standard.";
        CQL_EVENT_FIELD_NEAR_MISS = "cql_event_field_near_miss" suggests Replacement
            => "A CQL field is a near miss of a field seen with the Falcon event the query pins with #event_simpleName.";
        CQL_EVENT_FUNCTION_AFTER_AGGREGATE = "cql_event_function_after_aggregate"
            => "A CQL eventSize(), eventInternals() or eventFieldCount() call comes after the first aggregate function, which LogScale refuses since 1.190.";
        CQL_CORRELATE_PLACEMENT = "cql_correlate_placement"
            => "CQL correlate() stands where its reference forbids: after an aggregate or a source function, inside another function's arguments, or with an aggregate in its queries.";
        CQL_MATCH_GUARD = "cql_match_guard"
            => "A CQL match guard is an aggregate function; a guard must be a filter.";
        CQL_REGEX_GROUP_UNDER_OR = "cql_regex_group_under_or"
            => "A CQL regex with named groups is an operand of or, where LogScale extracts none of its fields.";
        CQL_CORRELATE_AGGREGATE = "cql_correlate_aggregate"
            => "A Next-Gen SIEM correlation rule combines correlate() with another aggregate function, which CrowdStrike does not allow.";

        // --- YARA.

        // YARA (yara-1.0, #165). Errors are what YARA-X 1.x refuses (#1225),
        // and yara_x_only_syntax what a profile refuses; the warnings are
        // yara_slow_pattern through yara_meta_missing. yara_x_incompatible is
        // retired (opentide-cli's `explain::RETIRED`).
        YARA_PARSE_ERROR = "yara_parse_error"
            => "The YARA signature does not parse as YARA-X 1.x reads it.";
        YARA_INCLUDE = "yara_include"
            => "A YARA signature uses an include directive, which no platform resolves: each API takes one text with no file system behind it.";
        YARA_SIGNATURE_ALIAS = "yara_signature_alias"
            => "A YARA signature is a YAML alias instead of text written out in its own block.";
        YARA_EMPTY_SIGNATURE = "yara_empty_signature"
            => "The YARA signature has no rule, or only private or global rules.";
        YARA_DUPLICATE_RULE = "yara_duplicate_rule"
            => "Two YARA rules in one signature have the same name.";
        YARA_DUPLICATE_STRING = "yara_duplicate_string"
            => "Two strings of one YARA rule have the same identifier.";
        YARA_DUPLICATE_TAG = "yara_duplicate_tag" => "A YARA rule repeats a tag.";
        YARA_UNDEFINED_STRING = "yara_undefined_string"
            => "A YARA condition names a string ($id, #id, @id, !id or $prefix*) that the rule does not define.";
        YARA_UNREFERENCED_STRING = "yara_unreferenced_string"
            => "A YARA string is never used in the condition, which YARA-X refuses unless the condition uses them.";
        YARA_UNDEFINED_IDENTIFIER = "yara_undefined_identifier"
            => "A YARA identifier is neither a rule defined earlier in the signature nor an imported module, or is used as YARA-X refuses: a module field called as a function, a module function named without a call, or `entrypoint`.";
        YARA_RULE_IDENTIFIER_CONFLICT = "yara_rule_identifier_conflict"
            => "A YARA rule is named like a keyword, a built-in or an imported module.";
        YARA_UNKNOWN_MODULE = "yara_unknown_module"
            => "A YARA import names a module opentide does not know: it knows YARA-X's default modules except vt, and refuses magic, which YARA-X does not build by default.";
        YARA_MODULE_NOT_IMPORTED = "yara_module_not_imported"
            => "A YARA module field or function is used without importing its module.";
        YARA_UNKNOWN_MODULE_MEMBER = "yara_unknown_module_member"
            => "The YARA module has no such field or function, or the function takes other arguments.";
        YARA_TYPE = "yara_type"
            => "A YARA operator or function is applied to a value of the wrong type.";
        YARA_REGEXP = "yara_regexp" => "A YARA regular expression is invalid.";
        YARA_HEX_STRING = "yara_hex_string"
            => "A YARA hex string is invalid: an odd number of nibbles, a bad jump, or unbalanced alternatives.";
        YARA_STRING_MODIFIER = "yara_string_modifier"
            => "YARA-X refuses this combination of YARA string modifiers, or an xor or base64 argument is out of range.";
        YARA_NUMBER_OUT_OF_RANGE = "yara_number_out_of_range"
            => "A YARA integer, size suffix, jump bound or string index is outside the range YARA-X accepts.";
        YARA_X_ONLY_SYNTAX = "yara_x_only_syntax"
            => "This YARA uses syntax only YARA-X has, and the platform profile has yara_x_syntax refused: the platform may not accept it.";
        YARA_SLOW_PATTERN = "yara_slow_pattern"
            => "libyara warns that this YARA string or loop may slow scanning down.";
        YARA_ENTRYPOINT_DEPRECATED = "yara_entrypoint_deprecated" marks deprecated
            => "entrypoint is deprecated in libyara and refused by YARA-X (yara_undefined_identifier); use pe.entry_point or elf.entry_point.";
        YARA_SUSPICIOUS_EXPRESSION = "yara_suspicious_expression"
            => "A YARA condition is invariant, unsatisfiable or not boolean, or compares an integer with a boolean.";
        YARA_MODULE_UNCONFIRMED = "yara_module_unconfirmed"
            => "The YARA module is known but not confirmed on the platform's agents.";
        YARA_ENGINE_VERSION = "yara_engine_version"
            => "This YARA uses a feature newer than the YARA engine the platform's oldest agents run: those agents do not load the rule.";
        YARA_META_MISSING = "yara_meta_missing"
            => "A non-private YARA rule lacks a meta key the platform profile recommends.";

        // --- HarfangLab.
        // The YARA profiles of harfanglab-1.0 (1.2) and bitdefender-1.0.
        HARFANGLAB_RULE_KIND = "harfanglab_rule_kind"
            => "A HarfangLab block sets both sigma and yara; a block is one kind.";
        HARFANGLAB_YARA_FORM = "harfanglab_yara_form"
            => "A HarfangLab yara object sets signature together with decomposed keys (meta, strings, condition or imports).";
        HARFANGLAB_YARA_SECTION_HEADER = "harfanglab_yara_section_header"
            => "A decomposed HarfangLab YARA fragment contains a strings:, condition: or rule header, which deploy writes itself.";
        HARFANGLAB_YARA_IMPORT = "harfanglab_yara_import"
            => "A decomposed HarfangLab YARA imports entry is not a module the YARA language knows.";
        HARFANGLAB_YARA_OS = "harfanglab_yara_os"
            => "A decomposed HarfangLab YARA meta.os system is not Windows, MacOS or Linux (spelled so; a value may join several with commas and no blanks), or the list is empty or names a system twice.";
        HARFANGLAB_YARA_SCORE = "harfanglab_yara_score"
            => "A decomposed HarfangLab YARA meta.score number is outside 0 to 100.";
        HARFANGLAB_YARA_RULE_NAME = "harfanglab_yara_rule_name"
            => "The YARA rule name deploy derives from the rule name is a YARA keyword or keeps a character other than an ASCII letter, digit or underscore.";
        HARFANGLAB_SIGMA_GROUP_MIXED = "harfanglab_sigma_group_mixed"
            => "A HarfangLab Sigma selection name has entries both with and without a group; either every entry of a name has a group or none does.";
        HARFANGLAB_SIGMA_EMPTY = "harfanglab_sigma_empty"
            => "A HarfangLab Sigma block's logsource.service or a selection's group is the empty string, which names nothing; write it, or leave the key out.";
        HARFANGLAB_SIGMA_NAME = "harfanglab_sigma_name"
            => "A HarfangLab Sigma rule's name is longer than the 100 characters the tenant stores; `opentide deploy` and its dry run refuse the rule.";
        HARFANGLAB_YARA_CONTEXT = "harfanglab_yara_context"
            => "A HarfangLab YARA rule's meta context is not a comma-joined list, without blanks, of file, memory, file.pe, file.elf, file.macho, file.pdf, process and thread.";
        HARFANGLAB_UNKNOWN_SETTING = "harfanglab_unknown_setting"
            => "A HarfangLab action, maturity or confidence is none of the words opentide knows, so the rule deploys as Alert, Experimental or Moderate instead.";
        HARFANGLAB_BLOCK_NOT_STABLE = "harfanglab_block_not_stable"
            => "A HarfangLab rule blocks or quarantines but its maturity is not Stable, so the agent only alerts.";

        // --- Exabeam.

        // The Exabeam Query Language (specifications exabeam-1.0, language).
        EXABEAM_PARSE_ERROR = "exabeam_parse_error"
            => "The Exabeam query does not parse: an unterminated string, an unbalanced bracket, a missing operand, an empty sequence query, or a comparison with a non-number.";
        EXABEAM_IMPLICIT_OPERATOR = "exabeam_implicit_operator"
            => "An Exabeam NOT stands between two terms with no AND or OR before it, which Exabeam calls invalid; write AND NOT or OR NOT.";
        EXABEAM_NOT_EQUAL = "exabeam_not_equal"
            => "Exabeam filters have no != operator; write NOT field:value.";
        EXABEAM_BARE_WILDCARD = "exabeam_bare_wildcard"
            => "A * alone is not an Exabeam query term.";
        EXABEAM_LEADING_SLASH = "exabeam_leading_slash" => "An Exabeam query cannot start with /.";
        EXABEAM_FREE_TEXT_SPECIAL = "exabeam_free_text_special"
            => "Unquoted Exabeam free text holds a character other than letters, digits, _, * and ?; put it in double quotes.";
        EXABEAM_UNKNOWN_FUNCTION = "exabeam_unknown_function"
            => "The call is not an Exabeam function: RGX, RGXi, WLD and WLDi in a filter, an aggregation or RGX_EXTRACT in SELECT.";
        EXABEAM_FUNCTION_ARITY = "exabeam_function_arity"
            => "An Exabeam function gets the wrong arguments: a filter function takes one string, an aggregation one field (* for COUNT only), RGX_EXTRACT an optional field and a pattern.";
        EXABEAM_REGEX = "exabeam_regex"
            => "The Exabeam regular expression is not valid RE2: a syntax error, a back-reference, look-around, an atomic group or a possessive quantifier.";
        EXABEAM_RANGE = "exabeam_range"
            => "The Exabeam range or CIDR block is invalid: a bound that is not a number, IPv4 address, datetime or *, mixed kinds, low above high, two open bounds, mismatched brackets, or a bad network.";
        EXABEAM_IPV6_RANGE = "exabeam_ipv6_range"
            => "An Exabeam range or CIDR block holds an IPv6 address; Exabeam ranges are IPv4 only.";
        EXABEAM_TIME_EXACT = "exabeam_time_exact"
            => "An Exabeam time field (time, approxLogTime, ingest_time, raw_log_time) is matched with an exact value; Search matches time with a range only.";
        EXABEAM_CONTEXT_TABLE_OR = "exabeam_context_table_or"
            => "An Exabeam context table lookup is under OR; lookups combine with AND or AND NOT only.";
        EXABEAM_CONTEXT_TABLE_LIMIT = "exabeam_context_table_limit"
            => "An Exabeam query has more than two context table lookups.";
        EXABEAM_ADVANCED_IN_RULE = "exabeam_advanced_in_rule"
            => "A correlation rule sequence query uses Exabeam's advanced operators (SELECT, WHERE, pipes and the rest), which are Search only.";
        EXABEAM_KEYWORD_CASE = "exabeam_keyword_case"
            => "An Exabeam clause keyword, aggregation or RGX_EXTRACT is in mixed case; write it all upper or all lower case.";
        EXABEAM_CLAUSE_ORDER = "exabeam_clause_order"
            => "Exabeam clauses are out of order, or one appears twice in a statement: SELECT, FROM, WHERE, AS, GROUP-BY, ORDER-BY, LIMIT.";
        EXABEAM_PIPE_LIMIT = "exabeam_pipe_limit" => "An Exabeam query has more than five pipes.";
        EXABEAM_RGX_EXTRACT_LIMIT = "exabeam_rgx_extract_limit"
            => "An Exabeam query has more than three RGX_EXTRACT calls.";
        EXABEAM_RESERVED_ALIAS = "exabeam_reserved_alias"
            => "An Exabeam AS name is one of the Search guide's reserved words.";
        EXABEAM_GROUP_BY_SELECT_STAR = "exabeam_group_by_select_star"
            => "An Exabeam GROUP-BY is combined with SELECT *.";
        EXABEAM_GROUP_BY_COLUMN = "exabeam_group_by_column"
            => "An Exabeam selected column is neither in GROUP-BY nor aggregated.";
        EXABEAM_FOREACH_CLAUSE = "exabeam_foreach_clause"
            => "An Exabeam FOREACH sub-query has GROUP-BY or ORDER-BY.";
        EXABEAM_FOREACH_REFERENCE = "exabeam_foreach_reference"
            => "An Exabeam @field reference is outside a FOREACH sub-query.";
        EXABEAM_FOREACH_POSITION = "exabeam_foreach_position"
            => "An Exabeam FOREACH is the first statement; it runs on the result of a preceding query.";
        EXABEAM_MIXED_BOOLEAN = "exabeam_mixed_boolean"
            => "Exabeam AND and OR are mixed at one level without parentheses; Exabeam does not document their precedence.";
        EXABEAM_IMPLICIT_AND = "exabeam_implicit_and"
            => "Two Exabeam terms, not both free text, stand side by side and are read as AND; write AND.";
        EXABEAM_SINGLE_GROUP = "exabeam_single_group"
            => "Parentheses hold a single Exabeam expression, which the Search guide calls an error; drop them.";
        EXABEAM_PIPE_MISUSE = "exabeam_pipe_misuse"
            => "An Exabeam statement after a pipe follows no SELECT or uses none of its columns; write one query with AND or WHERE.";
        EXABEAM_WILDCARD_IN_PHRASE = "exabeam_wildcard_in_phrase"
            => "A quoted Exabeam value with a space holds * or ?, which Exabeam does not expand inside a phrase.";
        EXABEAM_UNQUOTED_VALUE = "exabeam_unquoted_value"
            => "An Exabeam field value is a bare word that is not a number, boolean, null, IP address or @field; Exabeam documents string values in double quotes.";
        EXABEAM_LEGACY_REGEX = "exabeam_legacy_regex"
            => "An Exabeam value between slashes may be read as a regular expression; write RGX(\"...\") for a pattern, or drop the slashes for a path.";
        EXABEAM_UNKNOWN_FIELD = "exabeam_unknown_field"
            => "The field is not in Exabeam's Common Information Model, a platform field, a c_ or m_ field, or an AS name defined earlier in the query; a tenant's parsers may still define it.";
        EXABEAM_STRING_FIELD_NUMBER = "exabeam_string_field_number"
            => "An unquoted number is matched against a field the Exabeam Common Information Model types as a string; Exabeam requires the number in double quotes.";
        EXABEAM_UNKNOWN_VALUE = "exabeam_unknown_value"
            => "An Exabeam activity_type, subject or outcome value is not one the Common Information Model lists; a tenant's parsers may still emit it.";
        // Exabeam block constraint codes and advisories (platform exabeam-1.0).
        EXABEAM_SEQUENCES = "exabeam_sequences"
            => "An Exabeam block's sequences is not a non-empty list of sequences, each with a non-blank query.";
        EXABEAM_CORRELATION = "exabeam_correlation"
            => "An Exabeam block has two or more sequences without correlation, one sequence with it, or a correlation that is not within and group_by.";
        EXABEAM_THRESHOLD_FUNCTION = "exabeam_threshold_function"
            => "An Exabeam threshold function is not count, unique_count, value, max, min, sum or average, or its field is blank or missing.";
        EXABEAM_THRESHOLD_OPERATOR = "exabeam_threshold_operator"
            => "An Exabeam threshold operator is not allowed with its function: more_than or less_than, in or not_in for value.";
        EXABEAM_THRESHOLD_VALUE = "exabeam_threshold_value"
            => "An Exabeam threshold value does not have the shape its operator takes, or count and unique_count compare with a non-integer.";
        EXABEAM_GROUP_BY = "exabeam_group_by"
            => "An Exabeam group_by is not a list of one to three distinct non-blank fields (correlation.group_by may be empty).";
        EXABEAM_DURATION = "exabeam_duration"
            => "An Exabeam duration is not a whole number and a unit its field allows, or delay is outside 7 to 180 minutes.";
        EXABEAM_SEVERITY = "exabeam_severity"
            => "An Exabeam severity is not none, low, medium, high or critical.";
        EXABEAM_OUTCOME = "exabeam_outcome" => "An Exabeam outcome is not alert, case or none.";
        EXABEAM_EMAIL = "exabeam_email"
            => "An Exabeam email does not have a non-empty list of distinct addresses, or its subject is blank.";
        EXABEAM_SCHEDULE = "exabeam_schedule"
            => "An Exabeam schedule recurrence has an unknown every, a from or to that is not HH:MMZ, or day keys its every does not take.";
        EXABEAM_NAME_LENGTH = "exabeam_name_length"
            => "The Exabeam rule name is longer than 128 characters.";
        EXABEAM_CONTEXT_TABLE_TRIGGER = "exabeam_context_table_trigger"
            => "An Exabeam sequence whose query looks up a context table has a threshold; Exabeam requires trigger on first match.";
        EXABEAM_NAME_DUPLICATE = "exabeam_name_duplicate"
            => "Two enabled Exabeam blocks of the workspace resolve to the same rule name, compared without regard to case.";
        EXABEAM_OUTCOME_SILENT = "exabeam_outcome_silent"
            => "An Exabeam rule's outcome is none and it sends no email, so it only writes a rule-trigger event.";
        EXABEAM_CORRELATION_WINDOW = "exabeam_correlation_window"
            => "An Exabeam correlation window is shorter than the longest sequence threshold window.";

        // --- Google Security Operations (YARA-L).
        // YARA-L 2.0 (yara-l-1.0). Errors are what Google's compiler refuses;
        // the warnings are yaral_string_escape and yaral_deprecated_field
        // through yaral_reference_list_deprecated.
        YARAL_PARSE_ERROR = "yaral_parse_error"
            => "The YARA-L text does not parse, or a text holds a second rule.";
        YARAL_SECTION_HEADER = "yaral_section_header"
            => "A `google_secops` section text holds a section label, a `rule` header, or braces around a rule: deploy writes those, so each key holds its section's body only.";
        YARAL_SECTION_EMPTY = "yaral_section_empty"
            => "A YARA-L section key has no text. A plain YAML scalar that starts with `#` is a YAML comment, so it loads as null: write the text as a block scalar (`|`).";
        YARAL_SECTION_ALIAS = "yaral_section_alias"
            => "A YARA-L section key is a YAML alias: write the section out in the block, so the block shows what it deploys.";
        YARAL_SECTION_MISSING = "yaral_section_missing"
            => "A required YARA-L section is absent: `meta` in a rule file, `events` and `condition` in every rule.";
        YARAL_SECTION_ORDER = "yaral_section_order"
            => "A YARA-L section is repeated or out of order (meta, setup, events, match, outcome, condition, options, export).";
        YARAL_SECTION_UNAVAILABLE = "yaral_section_unavailable"
            => "The section is not part of this profile: `dedup`, `order`, `limit`, `select` and `unselect` are search sections; `meta`, `setup` and `options` are rule sections.";
        YARAL_META_DUPLICATE = "yaral_meta_duplicate"
            => "A meta key appears twice, or a meta value is not a double-quoted string.";
        YARAL_RESERVED_IDENTIFIER = "yaral_reserved_identifier"
            => "A YARA-L keyword is used as a rule name, meta key or variable, or a variable is named `$window_start` or `$window_end`.";
        YARAL_UNDEFINED_VARIABLE = "yaral_undefined_variable"
            => "A variable in `match`, `outcome` or `condition` is not defined by `events` or `outcome`, or an event variable of `events` is absent from `condition`.";
        YARAL_MULTI_EVENT_MATCH = "yaral_multi_event_match"
            => "A rule with two or more event variables has no `match` section.";
        YARAL_MATCH_SHAPE = "yaral_match_shape"
            => "The `match` block is not a YaraLMatch: `group_by` and `window`, and `pivot` and `direction` exactly when `type` is `sliding`.";
        YARAL_MATCH_VARIABLE = "yaral_match_variable"
            => "A `match` name is not a placeholder bound in `events`.";
        YARAL_MATCH_WINDOW = "yaral_match_window"
            => "The match window is outside its bounds (hop and sliding 1m to 14d in a rule, 1m to 48h in a search; tumbling 1m to 72h) or has a unit other than m, h or d.";
        YARAL_CONDITION_SHAPE = "yaral_condition_shape"
            => "The condition is not one Google compiles: `not` or a comma on event terms, `or` across too many event variables or in an unbounded condition, or non-existence without a window and a bounded event.";
        YARAL_NOCASE_ON_ENUM = "yaral_nocase_on_enum"
            => "`nocase` is applied to a comparison with an enumerated UDM field.";
        YARAL_OUTCOME_LIMIT = "yaral_outcome_limit"
            => "A rule or search assigns more than 20 outcome variables.";
        YARAL_OUTCOME_AGGREGATION = "yaral_outcome_aggregation"
            => "With `match`, an outcome reads an event field, or a placeholder that is not a `match` variable, outside an aggregation; or it aggregates an outcome variable.";
        YARAL_UNKNOWN_FUNCTION = "yaral_unknown_function"
            => "The function is not in Google's YARA-L function list, or it takes a different number of arguments.";
        YARAL_FUNCTION_UNAVAILABLE = "yaral_function_unavailable"
            => "The function exists, but not in this profile (rules or search).";
        YARAL_UNKNOWN_UDM_FIELD = "yaral_unknown_udm_field"
            => "The field path is not in the Unified Data Model.";
        YARAL_ENUM_VALUE = "yaral_enum_value"
            => "The value is not one of the enumerated UDM field's values.";
        YARAL_TYPE = "yaral_type"
            => "An operator or function is applied to a value of the wrong type: a count compared with a string, `any` or `all` on a map key, `nocase` on a number.";
        YARAL_REGEX = "yaral_regex" => "The regular expression is not valid RE2.";
        YARAL_STRING_ESCAPE = "yaral_string_escape"
            => "A double-quoted string holds an escape Google does not document (only backslash, double quote, n, r and t); the tenant decides whether it compiles.";
        YARAL_REFERENCE_LIST_LIMIT = "yaral_reference_list_limit"
            => "More `in` statements than the profile allows (rules: 10, 5 with regex, 5 with cidr; search: 7, 4, 2).";
        YARAL_OPTION = "yaral_option" => "An unknown option, or an option value of the wrong kind.";
        YARAL_EXPORT_VALUE = "yaral_export_value"
            => "An `export` `write_row` value is not an outcome variable: Google exports outcome variables only.";
        YARAL_WINDOW_BOUND = "yaral_window_bound"
            => "`window_start` or `window_end` is used in `events`, or in a rule or search with no `match` window.";
        YARAL_DEPRECATED_FIELD = "yaral_deprecated_field" marks deprecated => "The UDM field is deprecated.";
        YARAL_UNFILTERED_EVENT = "yaral_unfiltered_event"
            => "An event variable has no equality on `metadata.event_type`, `metadata.log_type` or `metadata.product_name`, so the rule scans every event.";
        YARAL_LEADING_WILDCARD_REGEX = "yaral_leading_wildcard_regex"
            => "The regular expression starts with `.*` without an anchor: RE2 matches anywhere already, and the prefix only costs time.";
        YARAL_REFERENCE_LIST_DEPRECATED = "yaral_reference_list_deprecated" marks deprecated
            => "Reference lists are deprecated from May 2027 and migrate to data tables by July 2027: use a data table (`%table.column`).";
        // The constraints and advisories of google-secops-1.0.
        GOOGLE_SECOPS_RULE_NAME = "google_secops_rule_name"
            => "The Google SecOps rule `name` is not a YARA-L identifier, or is a keyword.";
        GOOGLE_SECOPS_SEVERITY = "google_secops_severity"
            => "`severity` or `priority` is not `Info`, `Low`, `Medium`, `High`, or `Critical`.";
        GOOGLE_SECOPS_RUN_FREQUENCY = "google_secops_run_frequency"
            => "`run_frequency` is not `LIVE`, `LIVE_CUSTOMIZABLE`, `HOURLY_CUSTOMIZABLE`, or `DAILY`; Google's legacy `HOURLY` is refused.";
        GOOGLE_SECOPS_SCHEDULE = "google_secops_schedule"
            => "`schedule` is set without a customizable `run_frequency`, or its `late_arriving_data_adjustment` is not a positive duration.";
        GOOGLE_SECOPS_META_KEY = "google_secops_meta_key"
            => "A block `meta` key is not an identifier, is a keyword or a key deploy derives, or its value is not a string.";
        GOOGLE_SECOPS_RISK_SCORE_MISSING = "google_secops_risk_score_missing"
            => "`outcome` assigns no `$risk_score`, so every detection gets the instance's default score.";
        GOOGLE_SECOPS_RULE_ID_LITERAL = "google_secops_rule_id_literal"
            => "The rule compares `detection.detection.rule_id` with a literal `ru_` id, which differs per tenant: match `detection.detection.rule_name` instead.";
        GOOGLE_SECOPS_LIVE_FREQUENCY_UNAVAILABLE = "google_secops_live_frequency_unavailable"
            => "`run_frequency` is `LIVE` on a multi-event rule: Google stores `LIVE_CUSTOMIZABLE`, so the block differs from the tenant on every deploy.";

        // --- Microsoft Sentinel rule blocks.
        // The scheduled-rule bounds of sentinel-1.0 (#1916).
        SENTINEL_FREQUENCY = "sentinel_frequency"
            => "`scheduling.frequency` is shorter than 5 minutes or longer than 14 days.";
        SENTINEL_LOOKBACK = "sentinel_lookback"
            => "`scheduling.lookback` is shorter than 5 minutes, longer than 14 days, or shorter than `frequency`.";
        // The limits Microsoft documents for a rule (#4693).
        SENTINEL_ENTITY_MAPPING_LIMIT = "sentinel_entity_mapping_limit"
            => "`entities` has more than 10 mappings, or a mapping has more than 3 identifiers.";
        SENTINEL_CUSTOM_DETAILS_LIMIT = "sentinel_custom_details_limit"
            => "`alert.custom_details` has more than 20 details.";

        // --- Exclusions, `configurations.<platform>.exclusions` (RFC 0025).
        EXCLUSION_INVALID = "exclusion_invalid"
            => "An exclusion's shape is wrong: a missing or unknown key, a bad `name`, a condition with no operator or two, an empty list or string, a network with host bits or a `/0`, both or neither of `match` and `raw`, `let` without `raw` or outside KQL, or the form before exclusions 1.0 (`query`, `tenant`).";
        EXCLUSION_FIELD = "exclusion_field"
            => "A condition's `field` is not a field name of the block's language.";
        EXCLUSION_FIELD_UNKNOWN = "exclusion_field_unknown"
            => "An applicable exclusion's condition is on a field that opentide's catalogue of the platform does not have.";
        EXCLUSION_DUPLICATE = "exclusion_duplicate"
            => "Two exclusions have the same `name`: twice in a rule block or in `exclusions.toml`, or in both for one rule and platform.";
        EXCLUSION_TARGETS = "exclusion_targets"
            => "An entry of `exclusions.toml` names no rule: `conditions` needs `rules` or `flags`.";
        EXCLUSION_UNUSED = "exclusion_unused"
            => "An entry of `exclusions.toml` targets no rule block, so it removes nothing.";
        EXCLUSION_UNKNOWN_TENANT = "exclusion_unknown_tenant"
            => "An exclusion names a tenant that is not configured for the block's platform, or, in `exclusions.toml`, for any platform of its `match`.";
        EXCLUSION_ADDS_ALERTS = "exclusion_adds_alerts"
            => "An applicable exclusion could make its rule alert where it did not: the rule alerts because something is missing, too few or not seen before, or has a form that cannot be judged.";
        EXCLUSION_UNSUPPORTED = "exclusion_unsupported"
            => "An applicable exclusion is on a platform that does not compile exclusions, so it would be dropped.";
        EXCLUSION_NOT_A_FILTER = "exclusion_not_a_filter"
            => "An exclusion's `raw` does more than remove rows: only `where`, `filter`, `search` and `join kind=leftanti` stages are filters.";
        EXCLUSION_OPERATOR_UNSUPPORTED = "exclusion_operator_unsupported"
            => "An applicable exclusion has an operator, a value or a `raw` that its platform cannot compile, or cannot compare without case.";
        EXCLUSION_LET = "exclusion_let"
            => "A `let` of an exclusion has a name that is no identifier or is bound to different values, a value that is not a string, number or boolean, or shadows one the query declares.";
        EXCLUSION_QUERY = "exclusion_query"
            => "The query compiled with an exclusion fails the language check, and the query without it does not.";
        EXCLUSION_MISSING_EXPIRY = "exclusion_missing_expiry"
            => "A tenant-scoped exclusion, or an entry of `exclusions.toml`, has no `expires`.";
        EXCLUSION_LIFETIME = "exclusion_lifetime"
            => "An added or changed exclusion's `expires` is more than `max_lifetime` (365 days) after the head commit's date.";
        EXCLUSION_EXPIRING = "exclusion_expiring"
            => "An exclusion expires within `warn_before` (14 days).";
        EXCLUSION_EXPIRED = "exclusion_expired"
            => "An exclusion's `expires` is past, so deploy no longer applies it.";
        EXCLUSION_STATE_UNREADABLE = "exclusion_state_unreadable"
            => "A record of applied exclusions, `.opentide/states/exclusions/<uuid>.json`, does not read; a deploy replaces it.";
        // --- Splunk rule blocks.
        // The frequencies of splunk-1.0 (#4689).
        SPLUNK_FREQUENCY = "splunk_frequency"
            => "A Splunk block's `scheduling.schedule.frequency` is not 1 to 60 minutes, 1 to 24 hours or 1 to 30 days, so Splunk refuses the rule.";
        SPLUNK_FREQUENCY_UNEVEN = "splunk_frequency_uneven"
            => "A Splunk block's `scheduling.schedule.frequency` does not divide its hour or day, or is more than one day, so the rule's runs are not that far apart.";
        // Real-time rules (#4701).
        SPLUNK_REAL_TIME_BOUNDS = "splunk_real_time_bounds"
            => "A Splunk `Real Time` rule writes an `earliest` or `latest` time that is not a real-time one, so it never runs.";

        // --- Microsoft Defender rule blocks.
        DEFENDER_OUTPUT_COLUMNS = "defender_output_columns"
            => "A Defender custom detection must return the columns Defender requires.";
        // The constraints and advisory of microsoft-defender-1.0.
        MICROSOFT_DEFENDER_SCHEMA = "microsoft_defender_schema"
            => "`schema`, when set, is not `platform::microsoft_defender::1.0`.";
        MICROSOFT_DEFENDER_FREQUENCY = "microsoft_defender_frequency"
            => "`schedule.frequency` is not `NRT`, `<n>H` or `<n>D`.";
        MICROSOFT_DEFENDER_LOOKBACK = "microsoft_defender_lookback"
            => "`schedule.lookback` is not `<n>H` or `<n>D`, is set with `frequency: NRT`, is shorter than `frequency`, or is over 30 days.";
        MICROSOFT_DEFENDER_SEVERITY = "microsoft_defender_severity"
            => "`alert.severity` is not `Informational`, `Low`, `Medium`, `High`, or `Critical`.";
        MICROSOFT_DEFENDER_GROUPING = "microsoft_defender_grouping"
            => "`alert.grouping` is not `alert_per_event` or `single_alert`.";
        MICROSOFT_DEFENDER_CUSTOM_DETAILS = "microsoft_defender_custom_details"
            => "`alert.custom_details` is not a mapping of non-blank names to strings.";
        MICROSOFT_DEFENDER_ENTITY_KIND = "microsoft_defender_entity_kind"
            => "A key of `entities` is not one of the seventeen entity kinds.";
        MICROSOFT_DEFENDER_ENTITY_MAPPING = "microsoft_defender_entity_mapping"
            => "An entity kind does not hold a list, or a mapping is empty or names a field its kind does not have.";
        MICROSOFT_DEFENDER_ENTITY_IDENTIFIER = "microsoft_defender_entity_identifier"
            => "An entity mapping sets more than the four identifier fields Graph accepts.";
        MICROSOFT_DEFENDER_ACTION_KIND = "microsoft_defender_action_kind"
            => "A key of `actions` is not one of the sixteen automated actions.";
        MICROSOFT_DEFENDER_ACTION_TARGET = "microsoft_defender_action_target"
            => "An action does not hold a non-empty list, a target is empty or names a field its action does not take, or `device_groups` is not a non-empty list of names.";
        MICROSOFT_DEFENDER_ISOLATION_TYPE = "microsoft_defender_isolation_type"
            => "`isolation_type` is not `full` or `selective`.";
        MICROSOFT_DEFENDER_COLUMN = "microsoft_defender_column"
            => "A column name (an entity field, an action column, a custom detail's value) is blank or not a string.";
        // A block against its query's inferred output (#1885).
        MICROSOFT_DEFENDER_COLUMN_NOT_IN_OUTPUT = "microsoft_defender_column_not_in_output" suggests Replacement
            => "A column the block names (an entity field, an action column, a custom detail's value, an alert `{{placeholder}}`) is not a column of the query's output.";
        MICROSOFT_DEFENDER_REQUIRED_COLUMNS = "microsoft_defender_required_columns"
            => "The query's output lacks a column a custom detection needs for the tables it reads (`Timestamp`, and `DeviceId` and `ReportId` for a device table).";
        MICROSOFT_DEFENDER_COLUMN_TYPE = "microsoft_defender_column_type"
            => "An entity field or action column is mapped from an output column whose type is `dynamic`, `datetime`, `bool` or `timespan`.";
        MICROSOFT_DEFENDER_UNPROJECTED_OUTPUT = "microsoft_defender_unprojected_output" suggests Step
            => "The query returns columns no entity, action, custom detail or alert placeholder uses, from which Defender derives entity mappings of its own.";
        MICROSOFT_DEFENDER_SCOPE = "microsoft_defender_scope"
            => "`scope` is not `{device_groups: [...]}` with a non-empty list of non-blank names.";
        MICROSOFT_DEFENDER_INCIDENT = "microsoft_defender_incident"
            => "`incident` is not a mapping whose `exclude_from_correlation` is `true` or `false`.";
        MICROSOFT_DEFENDER_NO_ENTITIES = "microsoft_defender_no_entities"
            => "The block maps no entity, so the alert names no device, user, or mailbox to triage or act on.";
        MICROSOFT_DEFENDER_IMPACTED_ASSET_IDENTIFIER = "microsoft_defender_impacted_asset_identifier"
            => "A device or user mapping sets no strong identifier of its impacted asset.";
        // The limits Graph enforces on the alert (#1890, errors since #3500).
        MICROSOFT_DEFENDER_CUSTOM_DETAILS_LIMIT = "microsoft_defender_custom_details_limit"
            => "`alert.custom_details` has more than the 20 details Graph accepts per rule, or names longer than the 4 KB beyond which Defender drops every detail from the alert.";
        MICROSOFT_DEFENDER_PLACEHOLDER_LIMIT = "microsoft_defender_placeholder_limit"
            => "`alert.title` or `alert.description` references more than the three `{{Column}}` columns Graph accepts per field.";
        MICROSOFT_DEFENDER_NRT_QUERY = "microsoft_defender_nrt_query"
            => "A `frequency: NRT` rule's query is one Defender documents it cannot run continuously: it reads more than one table or a table outside the NRT list, joins, unions, uses externaldata, has a comment, or reads `EmailEvents`' `LatestDeliveryLocation` or `LatestDeliveryAction`.";
        // microsoft_defender_xdr_schedule is retired (#3500; opentide-cli's
        // `explain::RETIRED`); its constant stays below, outside the table.

        // --- Rapid7 SIEM's block (platform rapid7-1.0).
        RAPID7_ACTION = "rapid7_action"
            => "A Rapid7 action is not alert, investigation, notable or assess.";
        RAPID7_PRIORITY = "rapid7_priority"
            => "A Rapid7 priority is not info, low, medium, high or critical, is set with notable or assess, or is info with investigation.";
        RAPID7_THRESHOLD = "rapid7_threshold"
            => "A Rapid7 threshold has neither min nor max, one that is not a whole number from 1 to 5000, or min above max.";
        RAPID7_WINDOW = "rapid7_window"
            => "A Rapid7 threshold's within is not a whole number of minutes or hours, or is above 24h.";
        RAPID7_GROUP_BY = "rapid7_group_by"
            => "A Rapid7 group_by has more than 3 keys.";
        RAPID7_COUNT_BY = "rapid7_count_by"
            => "A Rapid7 count_by has more than 1 key.";
        RAPID7_ASSESS_EXPIRES = "rapid7_assess_expires"
            => "A Rapid7 rule with action assess switches itself off after 7 days.";
        // --- LEQL (Rapid7 SIEM, specs/languages/leql-1.0.md).
        LEQL_PARSE_ERROR = "leql_parse_error"
            => "The LEQL query does not parse: an unbalanced bracket or quote, a missing operator or value, an unknown clause or function, a `limit` or percentile out of range, a second `from`, `where` or `select`, or a `from` in a search.";
        LEQL_RULE_NEEDS_FROM = "leql_rule_needs_from"
            => "A Rapid7 detection rule's query has no `from(event_type = …)`.";
        LEQL_RULE_NEEDS_WHERE = "leql_rule_needs_where"
            => "A Rapid7 detection rule's query or exception has no `where(…)` that tests a key.";
        LEQL_CLAUSE_IN_RULE = "leql_clause_in_rule"
            => "A Rapid7 detection rule's query or exception uses `select`, `groupby`, `calculate`, `having`, `sort`, `limit` or `timeslice`, or an exception uses `from`.";
        LEQL_KEYWORD_IN_RULE = "leql_keyword_in_rule"
            => "A Rapid7 detection rule's query or exception searches by keyword: a word, a string or a regular expression with no key.";
        LEQL_IMPLICIT_AND = "leql_implicit_and"
            => "Two terms of a Rapid7 detection rule or exception have no `AND` or `OR` between them.";
        LEQL_BAD_NEGATION = "leql_bad_negation"
            => "A LEQL `!` stands before an operator family, or `NOT` before `=`, `>`, `<` or `==`.";
        LEQL_BAD_CIDR = "leql_bad_cidr"
            => "A LEQL `IP()` stands outside a key-value condition, or is not an IPv4 block with a prefix from /1 to /32.";
        LEQL_BAD_REGEX = "leql_bad_regex"
            => "A LEQL regular expression is one RE2 refuses, or has a flag other than `i`.";
        LEQL_GROUPBY_KEYS = "leql_groupby_keys"
            => "A LEQL `groupby` takes more than 5 keys.";
        LEQL_TIMESLICE = "leql_timeslice"
            => "A LEQL `timeslice` is neither 1 to 200 intervals nor a positive number of `s`, `m`, `h` or `d`.";
        LEQL_SELECT = "leql_select"
            => "A LEQL `select` is not the first clause, or stands with `groupby` or `calculate`.";
        LEQL_HAVING = "leql_having"
            => "A LEQL `having` names a function with a key that the query does not calculate.";
        LEQL_UNKNOWN_VALUE = "leql_unknown_value"
            => "A LEQL value is outside the closed list of its key, or a prefix or substring that matches none of it.";
        LEQL_VALUE_CASE = "leql_value_case"
            => "A LEQL `=` or `IN` value is in the closed list of its key only in another letter case.";
        LEQL_UNKNOWN_EVENT_TYPE = "leql_unknown_event_type"
            => "A LEQL `from(event_type = …)` names no event type of the synced Rapid7 catalogue.";
        LEQL_UNKNOWN_KEY = "leql_unknown_key"
            => "A LEQL key is not listed by the schema of the query's event type.";
        LEQL_TYPE_MISMATCH = "leql_type_mismatch"
            => "A LEQL condition compares a text key with `>` or `<`, or `IP()` with a key that is not an address.";
        LEQL_NOT_PRECEDENCE = "leql_not_precedence"
            => "A LEQL `NOT` stands before an `OR` that no parentheses close: Rapid7 does not document which binds first.";
        LEQL_CLAUSE_ORDER = "leql_clause_order"
            => "LEQL clauses are out of the reference's order (`where`, `groupby`, `calculate`, `having`, `sort`, `limit`, `timeslice`), or one is written twice.";
        LEQL_LOOSE_IN_RULE = "leql_loose_in_rule"
            => "A Rapid7 detection rule uses `loose`, which Rapid7 documents for searches only.";
        LEQL_CATALOGUE_NOT_SYNCED = "leql_catalogue_not_synced"
            => "The LEQL event type, key and value checks did not run: no Rapid7 catalogue is synced, or the event type is not known.";

        // --- Datadog Cloud SIEM.

        // The Datadog search syntax (rfc-datadog-cloud-siem, §6.7). Errors are
        // datadog_parse_error through datadog_range (a range's mixed bounds are a
        // warning), datadog_unescaped_colon, datadog_full_text_in_rule and
        // datadog_comparison_without_colon; datadog_unknown_attribute is a hint; the rest
        // are warnings. The last five are forms Datadog accepts yet never matches as
        // written (the probes of #1918).
        DATADOG_PARSE_ERROR = "datadog_parse_error"
            => "The Datadog search does not parse: an unbalanced bracket, a dangling operator, an empty group, a field with no value, two modifiers in a row, or an unclosed phrase.";
        DATADOG_UNESCAPED_SPECIAL = "datadog_unescaped_special"
            => "A Datadog search term holds an unescaped `!`, or a value starts with an unescaped `-`, which Datadog reads as an exclusion: escape it with `\\`.";
        DATADOG_REGEX = "datadog_regex"
            => "A Datadog search term holds `~` or `^`: the search syntax has no regular expression, fuzzy or boost operator.";
        DATADOG_CIDR = "datadog_cidr"
            => "A Datadog `CIDR()` call does not name an `@attribute` first, has no block, or has an argument that is not an IPv4 or IPv6 CIDR block.";
        DATADOG_RANGE = "datadog_range"
            => "A Datadog range is malformed (a missing bound, a lower-case `to`), has an open bound (`*`) in a Logs Search, or mixes an inclusive and an exclusive bound.";
        DATADOG_MIXED_BOOLEAN = "datadog_mixed_boolean"
            => "A Datadog search puts OR beside an AND, written or implied, without parentheses: AND binds tighter, so the AND group is one operand of the OR.";
        DATADOG_LOWERCASE_OPERATOR = "datadog_lowercase_operator"
            => "A lower-case `and`, `or` or `not` stands between field clauses or in a value group, where Datadog reads it as a search term, not an operator.";
        DATADOG_CURLY_QUOTE = "datadog_curly_quote"
            => "A Datadog search holds a curly quote, which is not a quote: the words around it are searched as separate terms.";
        DATADOG_WILDCARD_IN_PHRASE = "datadog_wildcard_in_phrase"
            => "A `*` or `?` touches a word inside a quoted phrase, where it is a literal character, not a wildcard: the phrase never matches what it seems to.";
        DATADOG_UNESCAPED_COLON = "datadog_unescaped_colon"
            => "A Datadog search value holds an unescaped `:`, which Datadog refuses: only a field's `:` stands unescaped; escape it (`\\:`).";
        DATADOG_SYMBOL_OPERATOR = "datadog_symbol_operator"
            => "`&&`, `||` or `!` stands as a Datadog search operator: Datadog reads them as AND, OR and NOT, but its docs list them as characters to escape; write AND, OR or NOT.";
        DATADOG_DETACHED_OPERATOR = "datadog_detached_operator"
            => "A Datadog exclusion `-` is followed by a space.";
        DATADOG_FULL_TEXT_IN_RULE = "datadog_full_text_in_rule"
            => "A detection rule's query searches every attribute with `*:term`, which Datadog refuses in a detection rule (`The syntax *: is not supported here`).";
        DATADOG_CALCULATED_FIELD_IN_RULE = "datadog_calculated_field_in_rule"
            => "A detection rule's query names a calculated field (`#name`): real-time detection rules have none, so the clause never matches.";
        DATADOG_PIPELINES_ONLY = "datadog_pipelines_only"
            => "A Datadog search uses Observability Pipelines syntax (`_exists_:`, `_missing_:`, a quoted field name), which log search does not read the same way.";
        DATADOG_UNKNOWN_ATTRIBUTE = "datadog_unknown_attribute"
            => "A Datadog search field is a dotted bare key, searched as a tag, where an `@attribute` was probably meant.";
        DATADOG_COMPARISON_WITHOUT_COLON = "datadog_comparison_without_colon"
            => "A Datadog comparison is written without its colon (`@port>400`): Datadog accepts it but never matches it; write `@port:>400`.";
        DATADOG_DURATION_IN_RULE = "datadog_duration_in_rule"
            => "A detection rule's comparison carries a duration unit (`@duration:>1s`): a rule never matches it; write the number in the attribute's own unit.";
        DATADOG_CIDR_AS_VALUE = "datadog_cidr_as_value"
            => "A detection rule's query writes a CIDR block as a value (`@ip:10.0.0.0/8`), which is compared as text and never matches an address: use `CIDR(@ip, 10.0.0.0/8)`.";
        DATADOG_SLASH_REGEX = "datadog_slash_regex"
            => "A Datadog search value is written as a regular expression (`/ab+c/`): the search syntax has none, so it is searched as that literal text.";
        DATADOG_OR_FREE_TEXT = "datadog_or_free_text"
            => "A bare word follows `OR` right after a field clause (`@a:x OR y`): it is searched as free text, not as a value of the field; write `@a:(x OR y)`.";
        DATADOG_OCSF_ATTRIBUTE = "datadog_ocsf_attribute" suggests Replacement
            => "An `@ocsf.*` attribute is not an attribute of the Open Cybersecurity Schema Framework: OCSF fixes its attribute names, so a misspelling never matches an event.";
        DATADOG_OCSF_VALUE = "datadog_ocsf_value" suggests Replacement
            => "A literal compared with an OCSF enum attribute (`@ocsf.class_uid`, `@ocsf.severity_id`, any `*_id`) is not one of the values OCSF defines for it, so it never matches an event.";
        // Datadog block constraint codes and the advisory (rfc-datadog-cloud-siem, §5.9).
        DATADOG_METHOD_UNSUPPORTED = "datadog_method_unsupported"
            => "A Datadog detection method is not threshold, new_value, anomaly, impossible_travel, third_party or sequence (`hardcoded` is Datadog's own and cannot be created).";
        DATADOG_DURATION = "datadog_duration"
            => "A Datadog duration is not one of the values its key accepts (a window, a bucket, a learning period, forget_after).";
        DATADOG_WINDOW_ORDER = "datadog_window_order"
            => "A Datadog detection window is longer than the signal's keep_alive or max_duration.";
        DATADOG_QUERY_NAME = "datadog_query_name"
            => "A Datadog query name is not [a-z][a-z0-9_]*, or is a duplicate.";
        DATADOG_MEASURE = "datadog_measure"
            => "A Datadog query sets more than one measure, or new_value or location does not match the detection method.";
        DATADOG_DETECTION_OPTION = "datadog_detection_option"
            => "A Datadog detection key the method does not take, or a new_value setting Datadog refuses: a window, no forget_after, forget_after shorter than learning, learning_threshold not 0 or 1.";
        DATADOG_SIGNAL_GROUP_BY = "datadog_signal_group_by"
            => "A Datadog signal.group_by field is in no query's group_by.";
        DATADOG_CONDITION = "datadog_condition"
            => "A Datadog case condition does not parse, names an unknown query, does not suit the detection method or the window, or a query is in no condition.";
        DATADOG_SEVERITY = "datadog_severity"
            => "A Datadog case severity is not info, low, medium, high or critical.";
        DATADOG_CASE_NAME = "datadog_case_name"
            => "A Datadog rule with more than one case leaves a case unnamed, or names two cases alike.";
        DATADOG_TAG = "datadog_tag"
            => "A Datadog tag would be refused: a character outside ASCII letters, digits and _ - : . /, a first character that is not a letter or a digit, a trailing :, or longer than 200 characters.";
        DATADOG_THIRD_PARTY = "datadog_third_party"
            => "A Datadog third-party rule's query sets more than query and group_by, a case has no query, or a case of another method has one.";
        DATADOG_SEQUENCE = "datadog_sequence"
            => "A Datadog sequence has fewer than two or more than ten steps, a step named twice, a step condition over an unknown query, a query in no step, or a step after the first without within.";
        DATADOG_SCHEDULE = "datadog_schedule"
            => "A Datadog schedule's rrule is not an RFC 5545 recurrence rule, its timezone is not an IANA time zone, or its start is not YYYY-MM-DDThh:mm:ss.";
        DATADOG_CALCULATED_FIELD = "datadog_calculated_field"
            => "A Datadog calculated field is set on a rule with no schedule, has no name or expression, or shares its name with another.";
        DATADOG_RULE_REFERENCE = "datadog_rule_reference"
            => "A Datadog signals query's rules names no rule of the workspace with a datadog block, the rule itself, or a rule with no Datadog id on the tenant; or rules is on a query that is not from: signals.";
        DATADOG_CONDITION_MIXED = "datadog_condition_mixed"
            => "A Datadog case condition mixes && and || in one group without parentheses, whose precedence Datadog does not document.";
        DATADOG_MESSAGE_TEMPLATE = "datadog_message_template"
            => "A Datadog signal message holds a tag that is a conditional or a helper by its form (`{{#is_mtach ...}}`, `{{evl \"...\"}}`) which Datadog's notification pages do not list.";

        // --- S1QL (SentinelOne STAR rule bodies and hunts, specs/languages/s1ql-1.0.md).
        //
        // Errors are the forms STAR rule creation refuses, auto-disables, or accepts and
        // never matches with a certain wrong result; warnings depend on the data. A query
        // that does not parse gets s1ql_parse_error (or s1ql_pipe_in_rule for a single
        // `|`) and no other finding. The last two are Tide only (a correlation sub-query).
        S1QL_PARSE_ERROR = "s1ql_parse_error"
            => "The S1QL query does not parse: an unbalanced bracket or parenthesis, a dangling operator, an empty group, a comparison with no right side, a list that holds a non-literal, an operator modifier the operator does not take, an unterminated string, a digit-led word that is not a number, or `->`.";
        S1QL_PIPE_IN_RULE = "s1ql_pipe_in_rule"
            => "A SentinelOne rule body holds a single `|`: a rule body is one filter expression, and the console refuses a pipeline (`Don't understand [|]`).";
        S1QL_BARE_STAR = "s1ql_bare_star"
            => "A SentinelOne rule body is `*`, or starts with a `*` that is not the left side of `contains` or `matches`: the console refuses it (`Don't understand [*]`).";
        S1QL_NOT_STAR = "s1ql_not_star"
            => "`field != *` in an S1QL query, which SentinelOne refuses (HTTP 400): absence is `!(field = *)`.";
        S1QL_NULL_COMPARISON = "s1ql_null_comparison"
            => "`field = null` or `field == null` in an S1QL query, which SentinelOne refuses in a rule body and in a hunt's filters before its first `limit`, `group` or `lookup` (HTTP 500 `Illegal value [null]`): absence is `!(field = *)`.";
        S1QL_UNPARENTHESISED_NEGATION = "s1ql_unparenthesised_negation"
            => "A `!` or `not` in an S1QL query negates the bare field, not the comparison that follows (or stands before `in` or a word operator): the rule matches nothing, or every event. Write `!(field contains 'x')`.";
        S1QL_LEGACY_OPERATOR = "s1ql_legacy_operator"
            => "An S1QL 1.0 operator (`ContainsCIS`, `StartsWithCIS`, `EndsWithCIS`, `RegExp`, `In Contains`, `In AnyCase`) in a 2.0 rule body, which SentinelOne accepts and never matches; `In (` is the 1.0 spelling of `in (` (warning).";
        S1QL_SHORTCUT_FIELD = "s1ql_shortcut_field"
            => "A `#name` shortcut field (`#hash`, `#cmdline`, `#ip`, …) in an S1QL rule body, where SentinelOne auto-disables the rule, or after a `|` in a hunt, which it refuses (`Don't understand [#]`). Name the fields.";
        S1QL_ANY_QUOTED_FIELD = "s1ql_any_quoted_field"
            => "A string literal in the field list of `any()` or `all()`, which SentinelOne refuses (HTTP 400 `Expected \")\"`): the list takes bare field names, with an escaped space for a name that holds one.";
        S1QL_INDEXED_ARRAY = "s1ql_indexed_array"
            => "An indexed array field (`resources[0].name`, or the name quoted) in an S1QL query, which SentinelOne refuses (HTTP 400): use the `[*]` wildcard accessor.";
        S1QL_BRACKET_KEY = "s1ql_bracket_key"
            => "A bracketed key (`field['key']`) in an S1QL query, which SentinelOne refuses (HTTP 400).";
        S1QL_BACKTICK = "s1ql_backtick"
            => "A backtick-quoted name in an S1QL query, which SentinelOne refuses (`Don't understand [`]`): write the dotted field name bare.";
        S1QL_ANYCASE_EQ = "s1ql_anycase_eq"
            => "`=:anycase` or `==:anycase` in an S1QL query, which matches nothing on a populated field: write `in:anycase ('value')`.";
        S1QL_UNKNOWN_FUNCTION = "s1ql_unknown_function"
            => "A call to a name the S1QL function reference does not list, which SentinelOne refuses (HTTP 400 `Unknown function`).";
        S1QL_REGEX_BACKSLASH = "s1ql_regex_backslash"
            => "A single backslash in the pattern of an S1QL `matches`: the string drops it before the regex sees it (`\\d` reaches the regex as `d`). Error before a letter, a digit, a regex operator or at the end; warning before a dot or other punctuation. Double the backslash.";
        S1QL_LITERAL_BACKSLASH = "s1ql_literal_backslash"
            => "A single backslash in an S1QL string literal that is not a `matches` pattern: the engine reads a backslash as an escape and drops it, so the value is not the path written. Double it, or use a raw string `r'…'`.";
        S1QL_REGEX_DOT = "s1ql_regex_dot"
            => "An unescaped dot between two word characters in the pattern of an S1QL `matches`, which matches any character.";
        S1QL_REGEX_TOO_LONG = "s1ql_regex_too_long"
            => "The pattern of an S1QL `matches` is longer than 1,000 bytes, SentinelOne's ceiling for a regular expression.";
        S1QL_CONTRADICTION = "s1ql_contradiction"
            => "An S1QL query ANDs one field with `=` to two different literals: no event carries both, so it matches nothing. Write `field in ('a', 'b')`.";
        S1QL_HYPHEN_FIELD = "s1ql_hyphen_field"
            => "A hyphen without spaces joins two dotted field names into one name in an S1QL query (`a.b-c.d`), which is null when no such field exists: write `a.b - c.d` to subtract.";
        S1QL_ALL_FIELD_SEARCH = "s1ql_all_field_search"
            => "`* contains …` or `* matches …` in an S1QL query: valid, but it searches every field, which is slow in a rule body.";
        S1QL_EVENT_TYPE_CASE = "s1ql_event_type_case"
            => "An S1QL `event.type` or `event.category` compared to a value that equals a documented one only without regard to case: `event.type` is matched exactly, so the rule matches nothing.";
        S1QL_SUBQUERY_TOO_LONG = "s1ql_subquery_too_long"
            => "A SentinelOne correlation sub-query is longer than 8,192 characters, which the API refuses.";
        S1QL_SUBQUERY_LEADING_NOT = "s1ql_subquery_leading_not"
            => "A SentinelOne correlation sub-query starts with `!`: the API accepts it and the rule misbehaves. Start with a positive term.";
        S1QL_FIELD_NEAR_MISS = "s1ql_field_near_miss" suggests Replacement
            => "A field in an S1QL query that SentinelOne's documented schema does not list but is one edit (two for names of 16 characters or more) from one it does: a hint, since third-party sources carry fields of their own.";
        S1QL_OCSF_FIELD = "s1ql_ocsf_field" suggests Replacement
            => "A field path in an S1QL query that is not an OCSF attribute path but is one edit (two for names of 16 characters or more) from one, in the one segment that fails to resolve (`src_endpiont.ip` for `src_endpoint.ip`): a hint. SentinelOne AI SIEM stores OCSF-normalised events with the OCSF attributes at the event root, and OCSF fixes its names, so a misspelling never matches such an event.";
        S1QL_OCSF_VALUE = "s1ql_ocsf_value" suggests Replacement
            => "A literal compared with an OCSF enum attribute in an S1QL query (`severity_id = 7`, `class_uid in (3002, 9999)`) is not a number OCSF gives that attribute, so no OCSF-normalised event carries it: a hint, since other sources may have a field of that name. A caption written where its number goes (`severity_id = 'High'`) has the number as its suggestion.";
        // The codes below are a hunt's only (`response.procedure.searches[]`, a PowerQuery
        // pipeline): each is a form SentinelOne refuses.
        S1QL_UNKNOWN_COMMAND = "s1ql_unknown_command" suggests Replacement
            => "A stage of a SentinelOne hunt starts with a word that is no PowerQuery command, which SentinelOne refuses (HTTP 400 `Unknown command`): `head` is `limit`.";
        S1QL_SORT_DIRECTION = "s1ql_sort_direction"
            => "`asc` or `desc` after a key of `sort` in a SentinelOne hunt, which SentinelOne refuses (HTTP 400): `sort -field` sorts downwards, `sort field` upwards.";
        S1QL_COLUMNS_STAR = "s1ql_columns_star"
            => "`columns *` in a SentinelOne hunt, which SentinelOne refuses (HTTP 400): name the columns.";
        S1QL_COMMAND_POSITION = "s1ql_command_position"
            => "A command of a SentinelOne hunt stands where SentinelOne refuses it: `union` and `join` only start a pipeline, `transpose` and `compare` only end one.";
        S1QL_DUPLICATE_LET = "s1ql_duplicate_let"
            => "`let` defines a name twice in one pipeline of a SentinelOne hunt, which SentinelOne refuses (HTTP 400 `duplicate definition of field`): use a new name.";
        S1QL_AMBIGUOUS_HYPHEN = "s1ql_ambiguous_hyphen" suggests Replacement
            => "A hyphen without spaces next to a name a SentinelOne hunt already uses (`total-min`), which SentinelOne refuses (HTTP 400 `Identifier is ambiguous`): write `total - min` to subtract.";
        S1QL_NAMED_SUBQUERY = "s1ql_named_subquery"
            => "`let`, `columns` or `group` gives a name to a query in parentheses in a SentinelOne hunt, which SentinelOne does not support: write the values, or use `join`.";
        S1QL_FIRST_LAST_WITHOUT_SORT = "s1ql_first_last_without_sort"
            => "`first()` or `last()` in a `group` of a SentinelOne hunt with no `sort` before it, which SentinelOne refuses: sort first, or use `min_by` or `max_by`.";
        S1QL_NOLIMIT_SUBQUERY = "s1ql_nolimit_subquery"
            => "`nolimit` and a membership subquery (`field in (filter | …)`) in one SentinelOne hunt, which SentinelOne refuses: drop one of the two.";
        S1QL_DOT_QUOTE = "s1ql_dot_quote"
            => "A quoted key after a dot (`field.\"key\"`) in the `columns`, `group` or `let` of a SentinelOne hunt, which SentinelOne refuses (HTTP 400): write the flattened field name.";
        S1QL_PRESENCE_IN_EXPRESSION = "s1ql_presence_in_expression"
            => "`field = *` in an aggregate's argument, in `let` or in `columns` of a SentinelOne hunt, which SentinelOne refuses (HTTP 400 `Don't understand [*]`): presence is `field != null` there, absence `field == null`.";
        S1QL_SUBQUERY_POSITION = "s1ql_subquery_position"
            => "A membership subquery (`field in (filter | …)`) stands after `group`, `sort` or `limit` in a SentinelOne hunt, which SentinelOne refuses (HTTP 400): filter with it first.";
        // --- Sigma (specification 2.1.0; design: sigma-language, opentide#1561).

        // Severity policy: an error is what pySigma refuses, what HarfangLab's tenant refuses
        // (a modifier outside its list, `count()`: #4196) or YAML broken; a warning is
        // the dialect's closed catalogue saying no, or a form that loads but never does
        // what it seems; a hint is taxonomy or convention advice. The dialect-dependent
        // severities (aggregation, unknown log source, unknown field) are the checks'.
        SIGMA_PARSE_ERROR = "sigma_parse_error"
            => "The Sigma file does not parse: broken YAML (a tab in indentation, an unclosed quote or bracket, a mis-indented line, an escape YAML does not have in a double-quoted string) or a condition with a syntax error; only the first is reported.";
        SIGMA_DUPLICATE_KEY = "sigma_duplicate_key"
            => "A Sigma mapping repeats a key: YAML 1.2 forbids it and PyYAML silently keeps the last, so a selection loses a test.";
        SIGMA_MISSING_ATTRIBUTE = "sigma_missing_attribute"
            => "A required key of a Sigma rule, correlation rule or filter is missing: `title`, `logsource` (with a `category`, a `product` or a `service`), `detection` and its `condition`, or the correlation and filter keys the specification marks mandatory.";
        SIGMA_ATTRIBUTE_TYPE = "sigma_attribute_type"
            => "A Sigma attribute has the wrong type or value: a `status`, `level` or correlation `type` outside its enumeration, an `id` that is not a UUID, a `date` or `modified` that is not YYYY-MM-DD, a `logsource` that is not a mapping, a `related` entry without its `id` or `type`, a `condition` that is null or not a string (a filter's cannot be a list), a field value that is an unquoted date, `.inf`, `.nan`, a number too large for a float or `!!binary` data, a `timespan` that is not `<n>[smhdMy]`, or, anywhere in the file, what YAML cannot load: a date the calendar does not have, or a tag it does not know or that does not fit its value.";
        SIGMA_UNKNOWN_IDENTIFIER = "sigma_unknown_identifier" suggests Replacement
            => "A Sigma condition names a search identifier the detection does not define.";
        SIGMA_PATTERN_MATCHES_NONE = "sigma_pattern_matches_none"
            => "A Sigma condition's `1 of` or `all of` pattern matches no search identifier of the detection.";
        SIGMA_UNKNOWN_MODIFIER = "sigma_unknown_modifier" suggests Replacement
            => "A Sigma field uses a value modifier the specification does not define.";
        SIGMA_MODIFIER_COMBINATION = "sigma_modifier_combination"
            => "A Sigma field's modifiers do not combine or do not suit the value: `i`, `m` or `s` without `re`, `utf16*` or `wide` without `base64` or `base64offset`, `all` on a single value, `exists` with a non-boolean, a numeric modifier on a non-number, a text modifier (`contains`, `cidr`, `base64`) on a number, a boolean or null, two value-type modifiers that conflict, or HarfangLab's `version` alone (an error the tenant refuses), beside a modifier other than `lt`/`lte`/`gt`/`gte`, or on a value that is not a quoted version (`'3.10'`).";
        SIGMA_INVALID_REGEX = "sigma_invalid_regex"
            => "A Sigma `re` value is not a regular expression that compiles (an error), or uses metacharacters the specification calls unsupported (a warning).";
        SIGMA_INVALID_CIDR = "sigma_invalid_cidr"
            => "A Sigma `cidr` value is not an IPv4 or IPv6 CIDR block, or is one with host bits set (`10.0.0.1/8` for `10.0.0.0/8`).";
        SIGMA_COMPARISON_DECIMAL = "sigma_comparison_decimal"
            => "A Sigma `gt`, `gte`, `lt` or `lte` value is a decimal, which HarfangLab's tenant refuses (HarfangLab dialect only).";
        SIGMA_AGGREGATION = "sigma_aggregation"
            => "A Sigma condition uses the Sigma 1 aggregation (`| count(field) by group > 5`) or `near`, which Sigma 2 removed: an error under the standard dialect; under HarfangLab's, an error for `count()`, which the tenant refuses, and a warning for the others, whose support is not documented.";
        SIGMA_MODIFIER_UNSUPPORTED = "sigma_modifier_unsupported"
            => "A Sigma field uses a modifier the specification defines but the dialect's list lacks (HarfangLab's closed list of modifiers, less those a 6.3.25 tenant refuses although its documentation lists them): an error, since the tenant refuses the rule.";
        SIGMA_UNKNOWN_LOGSOURCE = "sigma_unknown_logsource" suggests Replacement
            => "A Sigma log source's product, category or service is outside the dialect's catalogue (under HarfangLab's, which also needs a `product`, and a `category` or a listed `service`: an error where its tenant refuses the log source, and a warning where that is not known; a hint under the standard taxonomy).";
        SIGMA_UNKNOWN_FIELD = "sigma_unknown_field" suggests Replacement
            => "A Sigma field is not among the fields of its log source (under HarfangLab's catalogue: an error for one its tenant refuses, such as a field of another category, and a warning for a name not known to have been tried; a hint under the standard taxonomy, only where it lists that log source's fields).";
        SIGMA_UNUSED_IDENTIFIER = "sigma_unused_identifier"
            => "A Sigma search identifier is defined but no condition reaches it: not named, not covered by `them` or a pattern, and not prefixed with an underscore.";
        SIGMA_ALL_OF_THEM = "sigma_all_of_them"
            => "A Sigma condition says `all of them`, which the specification discourages: downstream users cannot filter unwanted matches; use `all of <pattern>`.";
        SIGMA_UNKNOWN_ATTRIBUTE = "sigma_unknown_attribute" suggests Replacement
            => "A Sigma rule has a top-level key the specification does not define (custom attributes are allowed).";
    }

    /// Retired in #3500 (Graph accepts any frequency and lookback): no check reports
    /// it and it is not in [`ALL`]; the constant stays so that the API does not break.
    #[deprecated(note = "retired: nothing reports this code")]
    pub const MICROSOFT_DEFENDER_XDR_SCHEDULE: &str = "microsoft_defender_xdr_schedule";
}

#[derive(Debug, Error)]
pub enum EngineError {
    #[error("{0}")]
    Message(String),
}

#[cfg(test)]
mod tests {
    use super::{
        CharLines, CompletionItem, CompletionKind, char_offset, clamp_finding_range,
        end_on_last_line, nonempty_range, utf16_prefix, utf16_to_points,
    };

    /// A finding's 1-based end column is exclusive and clamped to its line, and on the start's
    /// line the end is never before the start.
    #[test]
    fn a_finding_ends_at_its_column_on_its_line() {
        let lines = ["abcdef", "xyz"];
        assert_eq!(
            clamp_finding_range(&lines, 1, Some(2), Some(1), Some(5)),
            (0, 1, 0, 4)
        );
        assert_eq!(
            clamp_finding_range(&lines, 1, Some(2), Some(2), Some(3)),
            (0, 1, 1, 2)
        );
        assert_eq!(
            clamp_finding_range(&lines, 1, Some(2), Some(2), Some(99)),
            (0, 1, 1, 3)
        );
        assert_eq!(
            clamp_finding_range(&lines, 1, Some(3), Some(1), Some(0)),
            (0, 2, 0, 2)
        );
        assert_eq!(
            clamp_finding_range(&lines, 2, Some(1), Some(2), Some(1)),
            (1, 0, 1, 0)
        );
    }

    /// An item inserts its label unless it says otherwise, and its insert
    /// text is serialised only when it has one (#3453).
    #[test]
    fn an_item_inserts_its_own_text_when_it_has_one() {
        let plain = CompletionItem::new("101", CompletionKind::Value);
        assert_eq!(plain.insert_text, None);
        assert!(
            !serde_json::to_string(&plain)
                .unwrap()
                .contains("insert_text")
        );
        let policy = CompletionItem::new("Runtime · falco · 101", CompletionKind::Value)
            .with_insert_text("101  # Runtime");
        assert_eq!(policy.insert_text.as_deref(), Some("101  # Runtime"));
        let json = serde_json::to_value(&policy).unwrap();
        assert_eq!(json["insert_text"], "101  # Runtime");
    }

    /// A kind reads as the word it always had in JSON, and back.
    #[test]
    fn a_completion_kind_is_serialised_as_its_name() {
        for (kind, name) in [
            (CompletionKind::Keyword, "keyword"),
            (CompletionKind::Operator, "operator"),
            (CompletionKind::Command, "command"),
            (CompletionKind::Function, "function"),
            (CompletionKind::Plugin, "plugin"),
            (CompletionKind::Table, "table"),
            (CompletionKind::Type, "type"),
            (CompletionKind::Column, "column"),
            (CompletionKind::Property, "property"),
            (CompletionKind::Field, "field"),
            (CompletionKind::Variable, "variable"),
            (CompletionKind::Constant, "constant"),
            (CompletionKind::Macro, "macro"),
            (CompletionKind::Enum, "enum"),
            (CompletionKind::Reference, "reference"),
            (CompletionKind::Module, "module"),
            (CompletionKind::Value, "value"),
        ] {
            assert_eq!(kind.as_str(), name);
            assert_eq!(serde_json::to_value(kind).unwrap(), name);
            let read: CompletionKind = serde_json::from_value(name.into()).unwrap();
            assert_eq!(read, kind);
        }
        assert!(serde_json::from_value::<CompletionKind>("propery".into()).is_err());
    }

    const TEXTS: [&str; 6] = ["", "a", "é😀b", "a\r\nb\n", "😀😀\n\né", "x\ny😀z\n"];

    /// The converter kernels answer as a walk over the chars does.
    #[test]
    fn the_converters_answer_as_a_char_walk_does() {
        for text in TEXTS {
            let count = text.chars().count();
            for column in 0..count + 2 {
                let units: usize = text.chars().take(column).map(char::len_utf16).sum();
                assert_eq!(utf16_prefix(text, column), units, "{text:?} {column}");
                let at = text
                    .char_indices()
                    .nth(column)
                    .map_or(text.len(), |(at, _)| at);
                assert_eq!(char_offset(text, column), at, "{text:?} {column}");
            }
            let total: usize = text.chars().map(char::len_utf16).sum();
            for units in 0..=u32::try_from(total + 2).unwrap() {
                let (mut seen, mut points) = (0, 0);
                for ch in text.chars() {
                    if seen >= units as usize {
                        break;
                    }
                    seen += ch.len_utf16();
                    points += 1;
                }
                assert_eq!(utf16_to_points(text, units), points, "{text:?} {units}");
            }
        }
    }

    /// Texts with every kind of line break (#2849): `\n`, `\r\n`, a lone `\r`,
    /// a `\r` before a `\r\n`, and breaks at the ends and next to wide chars.
    const BREAKS: [&str; 11] = [
        "",
        "\r",
        "\n",
        "\r\n",
        "a\rb",
        "a\r\nb\n",
        "a\r\r\nb",
        "\r\n\r\n",
        "x\r\n\u{e9}\r\u{1F600}\nz\r",
        "\u{1F600}\r\u{1F600}\r\n\u{e9}",
        "ab\n\r",
    ];

    /// LSP 3.17's lines, written out from its text and independent of the
    /// proved code: `(start, content end)` in bytes, a line ending at `\n`, at
    /// `\r\n` (one break) or at a lone `\r`, and a last line after a final break.
    fn lsp_lines(text: &str) -> Vec<(usize, usize)> {
        let bytes = text.as_bytes();
        let (mut lines, mut start, mut i) = (Vec::new(), 0, 0);
        while i < bytes.len() {
            match bytes[i] {
                b'\n' => {
                    lines.push((start, i));
                    i += 1;
                    start = i;
                }
                b'\r' => {
                    lines.push((start, i));
                    i += if bytes.get(i + 1) == Some(&b'\n') {
                        2
                    } else {
                        1
                    };
                    start = i;
                }
                _ => i += 1,
            }
        }
        lines.push((start, bytes.len()));
        lines
    }

    /// What a client that follows LSP 3.17 reads at byte `offset` (floored to a
    /// char boundary): the line, the UTF-16 column and the code-point column.
    /// An offset between a `\r` and its `\n` is no position: the line's end.
    fn lsp_position(text: &str, offset: usize) -> (usize, usize, usize) {
        let floored = text.floor_char_boundary(offset);
        let lines = lsp_lines(text);
        let line = lines
            .iter()
            .rposition(|&(start, _)| start <= floored)
            .unwrap();
        let (start, end) = lines[line];
        let content = text.get(start..floored.min(end)).unwrap();
        (
            line,
            content.encode_utf16().count(),
            content.chars().count(),
        )
    }

    /// The byte of `(line, column)` in UTF-16 units as a client reads it: a
    /// column past the line is its end, a line past the text is the text's end.
    fn lsp_offset(text: &str, line: usize, column: usize) -> usize {
        let lines = lsp_lines(text);
        let Some(&(start, end)) = lines.get(line) else {
            return text.len();
        };
        let mut units = 0;
        for (at, ch) in text.get(start..end).unwrap().char_indices() {
            if units >= column {
                return start + at;
            }
            units += ch.len_utf16();
        }
        end
    }

    /// Every converter reads the lines as LSP 3.17 does: a lone `\r` ends a
    /// line, `\r\n` is one break, a CRLF line's range ends before its `\r`,
    /// and the offset between the two is the line's end.
    #[test]
    fn positions_follow_lsp_lines_for_every_break() {
        for text in BREAKS {
            let index = LineIndex::new(text);
            for offset in 0..=text.len() + 2 {
                let (line, units, _) = lsp_position(text, offset);
                let want =
                    Position::new(u32::try_from(line).unwrap(), u32::try_from(units).unwrap());
                assert_eq!(
                    offset_to_position(text, offset),
                    want,
                    "{text:?} @ {offset}"
                );
                assert_eq!(index.position(offset), want, "{text:?} @ {offset} (table)");
            }
            for line in 0..lsp_lines(text).len() + 2 {
                for column in 0..8 {
                    let want = lsp_offset(text, line, column);
                    let p =
                        Position::new(u32::try_from(line).unwrap(), u32::try_from(column).unwrap());
                    assert_eq!(
                        position_to_offset(text, p),
                        want,
                        "{text:?} @ {line}:{column}"
                    );
                    assert_eq!(index.offset(p), want, "{text:?} @ {line}:{column} (table)");
                }
            }
        }
    }

    /// An offset reads back as itself, but between a `\r` and its `\n`, which
    /// has no position: it reads back as the `\r`'s.
    #[test]
    fn positions_read_back_but_inside_a_crlf() {
        for text in BREAKS {
            for offset in (0..=text.len()).filter(|&o| text.is_char_boundary(o)) {
                let back = position_to_offset(text, offset_to_position(text, offset));
                let inside = offset > 0
                    && text.as_bytes().get(offset) == Some(&b'\n')
                    && text.as_bytes()[offset - 1] == b'\r';
                assert_eq!(
                    back,
                    if inside { offset - 1 } else { offset },
                    "{text:?} @ {offset}"
                );
            }
        }
    }

    /// A mark is the char count, line and code-point column of the offset
    /// floored to a char boundary (the column of the `\r` between a `\r` and
    /// its `\n`), lines as LSP 3.17 ends them.
    #[test]
    fn a_mark_is_the_floored_offsets_chars_line_and_column() {
        for text in TEXTS.into_iter().chain(BREAKS) {
            let lines = CharLines::new(text);
            for offset in 0..text.len() + 3 {
                let floored = text.floor_char_boundary(offset);
                let (line, _, column) = lsp_position(text, offset);
                let chars = text.get(..floored).unwrap().chars().count();
                assert_eq!(
                    lines.mark(text, offset),
                    (chars, line, column),
                    "{text:?} {offset}"
                );
            }
        }
    }

    /// A line starts after the break before it (`\n`, `\r\n` or a lone `\r`),
    /// in bytes; past the last line the answer is 0.
    #[test]
    fn a_line_starts_at_the_byte_after_the_break_before_it() {
        let lines = CharLines::new("a\r\né\rb\n");
        let starts: Vec<usize> = (0..6).map(|line| lines.line_start_byte(line)).collect();
        assert_eq!(starts, [0, 3, 6, 8, 0, 0]);
    }

    /// An empty or reversed range marks one character; an end at column 1
    /// moves back onto its last line, never before the start.
    #[test]
    fn ranges_mark_a_character_and_ends_stay_after_their_start() {
        assert_eq!(nonempty_range(2, 5, 2, 5), (2, 5, 2, 6));
        assert_eq!(nonempty_range(2, 5, 1, 9), (2, 5, 2, 6));
        assert_eq!(nonempty_range(2, 5, 3, 1), (2, 5, 3, 1));
        assert_eq!(end_on_last_line(1, 4, 2, 1, Some(9)), (1, 10));
        assert_eq!(end_on_last_line(1, 4, 2, 1, Some(1)), (1, 5));
        assert_eq!(end_on_last_line(1, 4, 3, 1, Some(7)), (2, 8));
        assert_eq!(end_on_last_line(1, 4, 2, 1, None), (1, 5));
        assert_eq!(end_on_last_line(1, 4, 2, 3, Some(7)), (2, 3));
    }

    #[test]
    fn a_build_that_sets_the_version_reports_it_and_any_other_the_crates() {
        // The candidate's binaries and wheel are built from a workspace at
        // `1.0.0` with `OPENTIDE_BUILD_VERSION=1.0.0-rc.1`: they report the candidate.
        assert_eq!(reported_version(Some("1.0.0-rc.1"), "1.0.0"), "1.0.0-rc.1");
        assert_eq!(reported_version(None, "1.0.0"), "1.0.0");
        assert_eq!(reported_version(Some(""), "1.0.0"), "1.0.0");
    }

    #[test]
    fn the_reported_version_is_the_builds_or_the_crates() {
        assert_eq!(
            VERSION,
            option_env!("OPENTIDE_BUILD_VERSION")
                .filter(|version| !version.is_empty())
                .unwrap_or(env!("CARGO_PKG_VERSION"))
        );
    }

    use super::word_start;

    /// #182: the character before the word may be wider than a byte.
    #[test]
    fn word_start_is_a_char_boundary_after_a_wide_character() {
        let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        assert_eq!(word_start("a b", word), 2);
        assert_eq!(word_start("abc", word), 0);
        let text = "wehrE\u{59a}ndsWith";
        assert_eq!(text.get(word_start(text, word)..).unwrap(), "ndsWith");
        let text = "x 日本name";
        assert_eq!(text.get(word_start(text, word)..).unwrap(), "name");
        assert_eq!(word_start("😀", word), "😀".len());
    }
    use super::*;

    /// Without a line table installed, a position is counted by reading the
    /// text: every offset of a multi-byte text, inside a character or past
    /// the end, reads as the table does, and an offset reads back.
    #[test]
    fn a_position_without_a_table_counts_utf16_units() {
        let src = "é😀
x😀é

日";
        let index = LineIndex::new(src);
        for offset in 0..=src.len() + 2 {
            assert_eq!(
                offset_to_position(src, offset),
                index.position(offset),
                "{offset}"
            );
        }
        let after = src.find('x').unwrap() + 1 + "😀".len();
        assert_eq!(offset_to_position(src, after), Position::new(1, 3));
        assert_eq!(offset_to_position(src, after - 1), Position::new(1, 1));
        assert_eq!(index.offset(Position::new(1, 3)), after);
        assert_eq!(
            index.offset(Position::new(1, 99)),
            src.find("\n\n").unwrap()
        );
        assert_eq!(index.offset(Position::new(0, 1)), "é".len());
    }

    /// #180: a span that ends inside a multi-byte character gave a panic.
    #[test]
    fn an_offset_inside_a_character_counts_from_its_start() {
        let src = "a\\é日😀";
        for offset in 0..=src.len() + 2 {
            let position = offset_to_position(src, offset);
            assert_eq!(LineIndex::new(src).position(offset), position, "{offset}");
        }
        // Byte 3 is inside `é` (bytes 2..4): its column is `é`'s start, 2.
        assert_eq!(offset_to_position(src, 3), Position::new(0, 2));
        let _ = span_to_range(src, ByteSpan::new(1, 4));
    }

    /// The table's per-line vectors are reserved once, from the count of
    /// breaks ahead of the build (`LineTable::line_hint`): five lines of
    /// `\n` reserve five entries, no more and no growth.
    #[test]
    fn the_line_table_reserves_its_lines_once() {
        let table = LineTable::new("a\nb\nc\nd\ne");
        assert_eq!(table.starts.len(), 5);
        assert_eq!(table.starts.capacity(), 5);
        assert_eq!(table.ascii.capacity(), 5);
        assert_eq!(LineTable::line_hint("a\nb\r\nc\rd"), 5);
    }

    #[test]
    fn line_index_matches_offset_to_position() {
        let text = "ab\n\u{1F600}c\r\n\nd é";
        let index = LineIndex::new(text);
        for (offset, _) in text
            .char_indices()
            .chain([(text.len(), ' '), (text.len() + 5, ' ')])
        {
            assert_eq!(
                index.position(offset),
                offset_to_position(text, offset),
                "{offset}"
            );
        }
    }

    /// A long non-ASCII line converts each offset by binary search, not by a
    /// scan from the line's start (8,000 kuery diagnostics on one line of
    /// non-ASCII text took 9 s).
    #[test]
    fn a_long_non_ascii_line_converts_in_linear_time() {
        let text = "\u{e9}:\"\u{fc} ".repeat(50_000);
        let index = LineIndex::new(&text);
        let started = std::time::Instant::now();
        let mut last = Position::new(0, 0);
        for offset in (0..text.len()).step_by(7) {
            last = index.position(offset);
        }
        assert!(last.character > 0);
        assert!(
            started.elapsed() < std::time::Duration::from_secs(2),
            "{:?}",
            started.elapsed()
        );
        assert_eq!(
            index.position(text.len()),
            offset_to_position(&text, text.len())
        );
    }

    /// `LineIndex` gives exactly what the scanning functions give, at every
    /// offset and every position: multi-byte UTF-8 (2, 3 and 4 bytes, the
    /// last two UTF-16 units), CRLF, tabs, empty lines, a text with and
    /// without a final newline, and positions past a line's or the text's end.
    #[test]
    fn line_index_agrees_with_the_scans_everywhere() {
        for text in [
            "",
            "\n",
            "ascii only\nsecond line\n",
            "ab\n\u{1F600}c\r\n\nd \u{e9}",
            "\tkey:\t\u{65e5}\u{672c}\u{8a9e}\r\n\t- \u{e9}t\u{e9} \u{1F600}\u{1F600} x\r\n\r\nend",
            "no final newline \u{e9}",
            "\u{1F600}",
        ] {
            let index = LineIndex::new(text);
            for offset in 0..=text.len() + 2 {
                assert_eq!(
                    index.position(offset),
                    offset_to_position(text, offset),
                    "{text:?} @ {offset}"
                );
            }
            let lines = u32::try_from(text.split('\n').count()).unwrap();
            for line in 0..=lines + 1 {
                for character in 0..=40 {
                    let p = Position::new(line, character);
                    assert_eq!(
                        index.offset(p),
                        position_to_offset(text, p),
                        "{text:?} @ {line}:{character}"
                    );
                }
            }
            for start in 0..=text.len() {
                let span = ByteSpan::new(start, (start + 3).min(text.len()));
                assert_eq!(
                    index.range(span),
                    span_to_range(text, span),
                    "{text:?} {span:?}"
                );
            }
        }
    }

    #[test]
    fn no_otide_in_crate_name() {
        assert!(
            !env!("CARGO_PKG_NAME").contains("otide")
                || env!("CARGO_PKG_NAME").starts_with("opentide")
        );
        assert!(env!("CARGO_PKG_NAME").starts_with("opentide"));
    }

    #[test]
    fn every_code_is_listed_once_and_described() {
        // `codes!` writes each code's constant, `ALL` entry and sentence
        // from one line, so none can be missing: this holds the table's
        // contents.
        let mut seen = std::collections::BTreeSet::new();
        for code in codes::ALL {
            assert!(seen.insert(*code), "{code} listed twice");
            assert!(
                !code.is_empty()
                    && code
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_'),
                "{code}: lower-case snake_case"
            );
            let text = codes::describe(code).unwrap_or_else(|| panic!("{code} has no description"));
            assert!(
                text.ends_with('.'),
                "{code}: one sentence ending in a period"
            );
        }
        assert_eq!(codes::describe("not_a_code"), None);
    }

    #[test]
    fn language_id_roundtrip() {
        for id in LanguageId::QUERY_LANGUAGES
            .iter()
            .copied()
            .chain([LanguageId::TideYaml])
        {
            assert_eq!(LanguageId::parse(id.as_str()), Some(id));
        }
        assert_eq!(LanguageId::parse("kusto"), Some(LanguageId::Kql));
        // `KQL` is Kusto. Kibana's language is `kuery`.
        assert_eq!(LanguageId::parse("KQL"), Some(LanguageId::Kql));
        assert_eq!(LanguageId::parse("kibana-kql"), Some(LanguageId::Kuery));
        assert_eq!(LanguageId::parse("sql"), None);
        assert_eq!(LanguageId::parse("esql"), Some(LanguageId::Esql));
        assert_eq!(LanguageId::from_extension("sql"), None);
        assert_eq!(LanguageId::from_extension("eql"), Some(LanguageId::Eql));
        assert_eq!(LanguageId::from_extension("falco"), Some(LanguageId::Falco));
        assert_eq!(LanguageId::parse("falco"), Some(LanguageId::Falco));
        assert_eq!(LanguageId::parse("cql"), Some(LanguageId::Cql));
        assert_eq!(LanguageId::parse("yara"), Some(LanguageId::Yara));
        assert_eq!(
            LanguageId::parse(LanguageId::Yara.as_str()),
            Some(LanguageId::Yara)
        );
        assert_eq!(LanguageId::from_extension("yar"), Some(LanguageId::Yara));
        assert_eq!(LanguageId::from_extension("yara"), Some(LanguageId::Yara));
        assert_eq!(LanguageId::parse("logscale"), Some(LanguageId::Cql));
        assert_eq!(LanguageId::from_extension("cql"), Some(LanguageId::Cql));
        // Exabeam's guides call it EQL; opentide's id is `exabeam`.
        assert_eq!(LanguageId::parse("exabeam"), Some(LanguageId::Exabeam));
        assert_eq!(
            LanguageId::from_extension("exabeam"),
            Some(LanguageId::Exabeam)
        );
        assert_eq!(LanguageId::parse("EQL"), Some(LanguageId::Eql));
        // With the asserts above, every extension the match names, each to its language.
        for (extension, id) in [
            ("kql", LanguageId::Kql),
            ("spl", LanguageId::Spl),
            ("esql", LanguageId::Esql),
            ("kuery", LanguageId::Kuery),
            ("lucene", LanguageId::Lucene),
            ("yaral", LanguageId::Yaral),
            ("yl2", LanguageId::Yaral),
            ("datadog", LanguageId::Datadog),
            ("s1ql", LanguageId::S1ql),
            ("sigma", LanguageId::Sigma),
        ] {
            assert_eq!(
                LanguageId::from_extension(extension),
                Some(id),
                "{extension}"
            );
        }
    }

    #[test]
    fn a_byte_order_mark_is_not_text() {
        let src = "\u{feff}a: é😀";
        assert_eq!(strip_bom(src), "a: é😀");
        assert_eq!(strip_bom("a: 1"), "a: 1");
        // Only one leading mark is a byte-order mark.
        assert_eq!(strip_bom("\u{feff}\u{feff}a"), "\u{feff}a");
        assert_eq!(strip_bom("a\u{feff}"), "a\u{feff}");
        assert_eq!(strip_bom_at(src, 4), ("a: é😀", 1));
        assert_eq!(strip_bom_at(src, 1), ("a: é😀", 0));
        assert_eq!(strip_bom_at("a: 1", 2), ("a: 1", 2));
        let stripped = strip_bom(src);
        assert_eq!(
            offset_to_position(stripped, stripped.len()),
            Position::new(0, 6)
        );
    }

    #[test]
    fn offset_to_position_handles_newlines() {
        let src = "abc\néé";
        let pos = offset_to_position(src, src.len());
        assert_eq!(pos.line, 1);
        assert_eq!(pos.character, 2);
    }

    /// Diagnostic ranges leave the process as UTF-16 code units. `é` is one
    /// unit (two UTF-8 bytes); an emoji outside the BMP is two units.
    #[test]
    fn offset_to_position_counts_utf16_for_accent_and_emoji() {
        let src = "aé😀";
        assert_eq!(offset_to_position(src, 0), Position::new(0, 0));
        assert_eq!(offset_to_position(src, 1), Position::new(0, 1));
        assert_eq!(offset_to_position(src, 1 + "é".len()), Position::new(0, 2));
        assert_eq!(offset_to_position(src, src.len()), Position::new(0, 4));

        let emoji_start = 1 + "é".len();
        let range = span_to_range(src, ByteSpan::new(emoji_start, src.len()));
        assert_eq!(range.start, Position::new(0, 2));
        assert_eq!(range.end, Position::new(0, 4));
        assert_eq!(range.end.character - range.start.character, 2);
    }

    #[test]
    fn offset_to_position_emoji_on_the_next_line() {
        let src = "a\n😀b";
        let after_emoji = "a\n😀".len();
        assert_eq!(offset_to_position(src, after_emoji), Position::new(1, 2));
        assert_eq!(offset_to_position(src, src.len()), Position::new(1, 3));
    }

    #[test]
    fn range_contains_inclusive_end() {
        let range = Range::new(Position::new(0, 1), Position::new(0, 4));
        assert!(range.contains(Position::new(0, 1)));
        assert!(range.contains(Position::new(0, 4)));
        assert!(!range.contains(Position::new(0, 0)));
    }

    /// Inside [`with_line_index`], `span_to_range` and `offset_to_position`
    /// on the installed text give what the scans give, everywhere, without
    /// scanning; on another text (even with the same content) they scan.
    #[test]
    fn the_installed_table_gives_what_the_scans_give() {
        for text in [
            "",
            "ascii only\nsecond line\n",
            "ab\n\u{1F600}c\r\n\nd \u{e9}",
            "\tkey:\t\u{65e5}\u{672c}\r\n\t- \u{e9}t\u{e9} \u{1F600} x\r\n\r\nend",
        ] {
            let scanned: Vec<Range> = (0..=text.len() + 2)
                .map(|start| span_to_range(text, ByteSpan::new(start, start + 2)))
                .collect();
            let before = scans_from_the_start();
            let installed: Vec<Range> = with_line_index(text, || {
                (0..=text.len() + 2)
                    .map(|start| span_to_range(text, ByteSpan::new(start, start + 2)))
                    .collect()
            });
            assert_eq!(installed, scanned, "{text:?}");
            assert_eq!(
                scans_from_the_start(),
                before,
                "{text:?}: scanned inside the scope"
            );

            // An empty text's address may be shared (a dangling pointer):
            // the same key then means the same, empty, content.
            if text.is_empty() {
                continue;
            }
            let copy = text.to_string();
            let before = scans_from_the_start();
            let other = with_line_index(text, || offset_to_position(&copy, copy.len()));
            assert_eq!(other, offset_to_position(text, text.len()));
            assert_eq!(
                scans_from_the_start(),
                before + 2,
                "another text is scanned"
            );
        }
    }

    /// A slice of the installed text is another text: its offsets count from
    /// its own start.
    #[test]
    fn a_slice_of_the_installed_text_is_scanned() {
        let text = "one\ntwo\nthree";
        let tail = text.get(4..).unwrap();
        let inside = with_line_index(text, || offset_to_position(tail, 4));
        assert_eq!(inside, Position::new(1, 0));
    }

    /// Scopes nest: the inner text's table is installed for the inner run,
    /// the outer's is back after it, also when the inner run panics, and
    /// nothing is installed after the outer scope.
    #[test]
    fn scopes_nest_and_restore_even_on_a_panic() {
        let outer = "a\nb";
        let inner = "x\ny\nz";
        with_line_index(outer, || {
            let before = scans_from_the_start();
            with_line_index(inner, || {
                assert_eq!(offset_to_position(inner, 4), Position::new(2, 0));
                // The same text again: nothing rebuilt, still installed.
                with_line_index(inner, || {
                    assert_eq!(offset_to_position(inner, 2), Position::new(1, 0));
                });
            });
            assert_eq!(offset_to_position(outer, 2), Position::new(1, 0));
            assert_eq!(scans_from_the_start(), before, "the tables were installed");
            let panicked = std::panic::catch_unwind(|| {
                with_line_index(inner, || panic!("inside"));
            });
            assert!(panicked.is_err());
            let before = scans_from_the_start();
            assert_eq!(offset_to_position(outer, 2), Position::new(1, 0));
            assert_eq!(scans_from_the_start(), before, "the outer table is back");
        });
        let before = scans_from_the_start();
        assert_eq!(offset_to_position(outer, 2), Position::new(1, 0));
        assert_eq!(scans_from_the_start(), before + 1, "nothing is installed");
    }

    /// Every `position_to_offset` call is one scan from the start of its text.
    #[test]
    fn position_to_offset_counts_each_scan_from_the_start() {
        let before = crate::scans_from_the_start();
        let source = "ab\ncd\n";
        let at = |line, character| {
            crate::position_to_offset(source, crate::Position { line, character })
        };
        assert_eq!(at(1, 1), 4);
        assert_eq!(crate::scans_from_the_start(), before + 1);
        assert_eq!(at(0, 2), 2);
        assert_eq!(crate::scans_from_the_start(), before + 2);
    }

    /// An information finding is `Information`, not the warning it is built from.
    #[test]
    fn an_information_diagnostic_has_information_severity() {
        let origin = crate::Position {
            line: 0,
            character: 0,
        };
        let range = crate::Range {
            start: origin,
            end: origin,
        };
        let info = crate::Diagnostic::information("code", "message", range);
        assert_eq!(info.severity, crate::Severity::Information);
        assert_eq!(info.code, "code");
        assert_eq!(info.message, "message");
        let warning = crate::Diagnostic::warning("code", "message", range);
        assert_ne!(warning.severity, crate::Severity::Information);
    }
}
