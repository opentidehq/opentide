//! One quoted-string scanner for every lexer (#2903, #2910), proved with
//! Verus (`.agents/skills/verus/SKILL.md`).
//!
//! A lexer reads a quoted string from its opening delimiter a byte at a time:
//! an escape takes the byte after it, a stop byte (a line break, a NUL) or
//! the end of the text leaves it unclosed, and the delimiter closes it. A
//! [`QuoteRule`] says which bytes do what, and [`quote_end`] scans by it
//! through a [`Skip`] memo: a scan that finds no close remembers where it
//! started and where it stopped, and a later scan from a delimiter it passed
//! fails without reading, so `"\"\"\"…` with no closing quote is read once,
//! not once per quote.
//!
//! Proved, for every text, rule and memo the lexer holds:
//!
//! - [`quote_end`] answers as [`quoted_ref`], the plain scan with no memo,
//!   whatever the memo holds, and leaves the memo true ([`Skip::wf`]).
//! - The end it returns is after the closing delimiter, which is ASCII, so on
//!   a char boundary, and inside the text.
//! - Its reads are paid ([`opentide_spec::paid`] with `k = 0`): every byte a
//!   scan reads is past the memo's front, which then moves over it, so over a
//!   lex the scans of one memo read each byte at most once
//!   ([`opentide_spec::lemma_chain_bound`] with `f = 1` per memo).
//!
//! A language keeps what is its own around the kernel: EQL's and ES|QL's
//! triple quotes, SPL's quote a word continues inside a search, KQL's typed
//! literals, and the trust in logos calling its callbacks at increasing
//! starts.

#[cfg(verus_keep_ghost)]
use opentide_spec::Work;
#[cfg(verus_keep_ghost)]
use opentide_spec::{lemma_ascii_char, no_work, paid};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8_valid_utf8, is_char_boundary};

verus! {

/// Whether bit `i` of `w` is set.
pub open spec fn bit(w: u128, i: u128) -> bool {
    (w >> i) & 1u128 == 1u128
}

/// Setting bit `k` of `w` sets it and leaves every other bit as it was.
proof fn lemma_set_bit(w: u128, k: u128, i: u128)
    requires
        k < 128,
        i < 128,
    ensures
        bit(w | (1u128 << k), i) == (bit(w, i) || i == k),
{
    assert(((w | (1u128 << k)) >> i) & 1u128 == 1u128 <==> (((w >> i) & 1u128 == 1u128) || i
        == k)) by (bit_vector)
        requires
            k < 128,
            i < 128,
    ;
}

/// A set of ASCII bytes: byte `c` is bit `c` of the `u128`, so a line feed
/// alone is `ByteSet(0x400)` ([`ByteSet::none`] and [`ByteSet::with`] build
/// one a byte at a time).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ByteSet(pub u128);

impl ByteSet {
    /// The bytes the set holds.
    pub open spec fn view(self) -> ISet<u8> {
        ISet::new(|c: u8| c < 128 && bit(self.0, c as u128))
    }

    /// No byte.
    #[must_use]
    pub const fn none() -> (r: Self)
        ensures
            r@ == ISet::<u8>::empty(),
    {
        let r = Self(0);
        proof {
            assert forall|c: u8| !r@.contains(c) by {
                let i = c as u128;
                assert((0u128 >> i) & 1u128 == 0u128) by (bit_vector);
            }
            assert(r@ =~= ISet::<u8>::empty());
        }
        r
    }

    /// This set and the ASCII byte `c`.
    #[must_use]
    pub const fn with(self, c: u8) -> (r: Self)
        requires
            c < 128,
        ensures
            r@ == self@.insert(c),
    {
        let r = Self(self.0 | (1u128 << c));
        proof {
            assert forall|d: u8| #[trigger] r@.contains(d) == self@.insert(c).contains(d) by {
                if d < 128 {
                    lemma_set_bit(self.0, c as u128, d as u128);
                }
            }
            assert(r@ =~= self@.insert(c));
        }
        r
    }

    /// Whether the set holds `c`.
    #[must_use]
    pub const fn contains(self, c: u8) -> (r: bool)
        ensures
            r == self@.contains(c),
    {
        c < 128 && (self.0 >> c) & 1 == 1
    }
}

/// What a backslash does inside a quoted string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Escape {
    /// A `\` takes the byte after it, unless the rule's `unescaped` holds that
    /// byte or the text ends after the `\`: then the string is unclosed, at
    /// the `\`. A multi-byte character's other bytes are never a delimiter, a
    /// stop or a `\`, so a byte at a time reads what a character at a time
    /// does.
    Backslash,
    /// libsinsp's (Falco): a `\` takes nothing; a delimiter right after a
    /// `\` does not close, every other one does, so `"\\"` stays open.
    Prev,
}

/// How a language reads a quoted string's body: the delimiter that closes
/// it, what a backslash does, the bytes that leave it unclosed where they
/// stand (`stops`), and the bytes a backslash cannot take (`unescaped`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuoteRule {
    /// The closing delimiter, the opening one too: ASCII, not `\`.
    pub delim: u8,
    /// What a backslash does.
    pub escape: Escape,
    /// The bytes that end the body unclosed, where they stand.
    pub stops: ByteSet,
    /// The bytes a [`Escape::Backslash`] cannot take: before one, the string
    /// is unclosed at the `\`.
    pub unescaped: ByteSet,
}

impl QuoteRule {
    /// A rule the kernel scans by: an ASCII delimiter, not `\` and no stop.
    pub open spec fn wf(self) -> bool {
        &&& self.delim < 128
        &&& self.delim != 0x5Cu8
        &&& !self.stops@.contains(self.delim)
    }
}

/// The plain scan of a quoted string's body from `i` under `rule`, with no
/// memo: `Ok` with the index after the closing delimiter, or `Err` with where
/// the string was left unclosed: a stop byte, a `\` before a byte it cannot
/// take or before the end, or the end.
pub open spec fn quoted_ref(b: Seq<u8>, rule: QuoteRule, i: int) -> Result<int, int>
    decreases b.len() - i,
{
    if i < 0 {
        Err(i)
    } else if i >= b.len() {
        Err(b.len() as int)
    } else if rule.escape is Backslash && b[i] == 0x5Cu8 {
        if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
            quoted_ref(b, rule, i + 2)
        } else {
            Err(i)
        }
    } else if rule.stops@.contains(b[i]) {
        Err(i)
    } else if b[i] == rule.delim && !(rule.escape is Prev && i > 0 && b[i - 1] == 0x5Cu8) {
        Ok(i + 1)
    } else {
        quoted_ref(b, rule, i + 1)
    }
}

/// A scan's answer, as the `Result` [`quoted_ref`] gives.
pub open spec fn res(r: Result<usize, usize>) -> Result<int, int> {
    match r {
        Ok(e) => Ok(e as int),
        Err(f) => Err(f as int),
    }
}

/// An end, as an `int`.
pub open spec fn opt(r: Option<usize>) -> Option<int> {
    match r {
        Some(e) => Some(e as int),
        None => None,
    }
}

/// The end [`quoted_ref`] closes at, or none.
pub open spec fn closed(r: Result<int, int>) -> Option<int> {
    match r {
        Ok(e) => Some(e),
        Err(_) => None,
    }
}

/// Where the lexer goes on after the scan of the string whose delimiter is
/// at `start`: after the string, or after the delimiter alone (an error).
pub open spec fn scan_end(start: int, r: Option<usize>) -> int {
    match r {
        Some(e) => e as int,
        None => start + 1,
    }
}

/// A scan from `i` ends inside the text: after a delimiter it read, or where
/// it was left unclosed, which is no delimiter.
pub proof fn lemma_quoted(b: Seq<u8>, rule: QuoteRule, i: int)
    requires
        rule.wf(),
        0 <= i <= b.len(),
    ensures
        match quoted_ref(b, rule, i) {
            Ok(e) => i < e <= b.len() && b[e - 1] == rule.delim,
            Err(f) => i <= f <= b.len() && (f == b.len() || b[f] != rule.delim),
        },
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_quoted(b, rule, i + 2);
            }
        } else if !rule.stops@.contains(b[i]) && !(b[i] == rule.delim && !(rule.escape is Prev
            && i > 0 && b[i - 1] == 0x5Cu8)) {
            lemma_quoted(b, rule, i + 1);
        }
    }
}

/// A scan that fails from `i` fails from after every delimiter at or after
/// `i` and before where it failed: the scan from `i` escaped that delimiter
/// (a `\` took it, or, under [`Escape::Prev`], it came right after a `\`) and
/// went on from the byte after it, as the scan from there does.
pub proof fn lemma_fails_from(b: Seq<u8>, rule: QuoteRule, i: int, f: int)
    requires
        rule.wf(),
        0 <= i,
        quoted_ref(b, rule, i) == Result::<int, int>::Err(f),
    ensures
        forall|k: int|
            i <= k < f && #[trigger] b[k] == rule.delim ==> quoted_ref(b, rule, k + 1) is Err,
    decreases b.len() - i,
{
    if i < b.len() {
        if rule.escape is Backslash && b[i] == 0x5Cu8 {
            if i + 1 < b.len() && !rule.unescaped@.contains(b[i + 1]) {
                lemma_fails_from(b, rule, i + 2, f);
                assert forall|k: int| i <= k < f && #[trigger] b[k] == rule.delim implies quoted_ref(
                    b,
                    rule,
                    k + 1,
                ) is Err by {
                    if k == i + 1 {
                        assert(quoted_ref(b, rule, i + 2) == quoted_ref(b, rule, k + 1));
                    }
                }
            }
        } else if !rule.stops@.contains(b[i]) {
            lemma_fails_from(b, rule, i + 1, f);
        }
    }
}

/// The plain scan of a body from `from`, a byte at a time: [`quoted_ref`].
pub fn quoted_body(b: &[u8], from: usize, rule: QuoteRule) -> (r: Result<usize, usize>)
    requires
        from <= b@.len(),
    ensures
        res(r) == quoted_ref(b@, rule, from as int),
{
    let backslash = match rule.escape {
        Escape::Backslash => true,
        Escape::Prev => false,
    };
    let len = b.len();
    let mut i = from;
    while i < len
        invariant
            len == b@.len(),
            from <= i <= len,
            backslash == (rule.escape is Backslash),
            quoted_ref(b@, rule, i as int) == quoted_ref(b@, rule, from as int),
        decreases len - i,
    {
        let c = b[i];
        if backslash && c == 0x5C {
            if i + 1 < len && !rule.unescaped.contains(b[i + 1]) {
                i += 2;
            } else {
                return Err(i);
            }
        } else if rule.stops.contains(c) {
            return Err(i);
        } else if c == rule.delim && (backslash || i == 0 || b[i - 1] != 0x5C) {
            return Ok(i + 1);
        } else {
            i += 1;
        }
    }
    Err(len)
}

/// No scan from after a delimiter in `lo..hi` closes.
#[verifier::opaque]
pub open spec fn fails(b: Seq<u8>, rule: QuoteRule, lo: int, hi: int) -> bool {
    forall|k: int|
        lo <= k < hi && k < b.len() && #[trigger] b[k] == rule.delim ==> quoted_ref(
            b,
            rule,
            k + 1,
        ) is Err
}

/// A scan that fails from after the delimiter at `start`, at `f`, fails from
/// every delimiter in `start..f`.
proof fn lemma_fails_record(b: Seq<u8>, rule: QuoteRule, start: int, f: int)
    requires
        rule.wf(),
        0 <= start,
        quoted_ref(b, rule, start + 1) == Result::<int, int>::Err(f),
    ensures
        fails(b, rule, start, f),
{
    lemma_fails_from(b, rule, start + 1, f);
    reveal(fails);
    assert forall|k: int|
        start <= k < f && k < b.len() && #[trigger] b[k] == rule.delim implies quoted_ref(
        b,
        rule,
        k + 1,
    ) is Err by {
        if k != start {
            assert(start + 1 <= k);
        }
    }
}

/// The memo of one rule's scans over one text: every scan from a delimiter in
/// `lo..hi` fails, `hi` being where a failed scan stopped. It counts the bytes
/// its scans read after their opening delimiter (`reads`: the bodies, and a
/// closing delimiter or the byte a failed scan stopped at), where the reading
/// has got to (`front`, a ghost) and where the last scan's token ended
/// (`last`, a ghost). A lexer keeps one per rule in its `extras`, fresh for
/// each text.
#[derive(Clone, Copy)]
pub struct Skip {
    lo: usize,
    hi: usize,
    reads: usize,
    front: Ghost<int>,
    last: Ghost<int>,
}

impl Skip {
    /// The bytes read and the front, as [`opentide_spec::Work`].
    pub closed spec fn work(self) -> Work {
        Work { reads: self.reads as int, front: self.front@ }
    }

    /// Where the last scan's token ended: the next scan starts there or later.
    pub closed spec fn last(self) -> int {
        self.last@
    }

    /// What the memo says of the text `b` is true, and its counts are in step:
    /// every scan from a delimiter in `lo..hi` fails; the memo lies inside the
    /// text, `hi` being where a failed scan stopped, which is no delimiter;
    /// the bytes read are at most where the reading has got to, which is
    /// inside the text and no further than the last token's end, or one past
    /// `hi`.
    pub closed spec fn wf(self, b: Seq<u8>, rule: QuoteRule) -> bool {
        &&& self.lo <= self.hi <= b.len()
        &&& fails(b, rule, self.lo as int, self.hi as int)
        &&& self.lo <= self.last@ <= b.len()
        &&& 0 <= self.reads <= self.front@ <= b.len()
        &&& self.front@ <= self.last@ || self.front@ <= self.hi + 1
        &&& self.lo < self.hi ==> self.hi == b.len() || b[self.hi as int] != rule.delim
        &&& self.lo == self.hi ==> self.front@ <= self.last@
    }

    /// A true memo's counts: the reads are at most the front, the front and
    /// the last end inside the text.
    pub proof fn lemma_wf(self, b: Seq<u8>, rule: QuoteRule)
        requires
            self.wf(b, rule),
        ensures
            0 <= self.work().reads <= self.work().front <= b.len(),
            0 <= self.last() <= b.len(),
    {
    }

    /// The memo that says nothing: true of every text and rule, nothing read.
    #[must_use]
    pub fn new() -> (r: Self)
        ensures
            forall|b: Seq<u8>, rule: QuoteRule| #[trigger] r.wf(b, rule),
            r.last() == 0,
            r.work() == no_work(),
    {
        let r = Skip { lo: 0, hi: 0, reads: 0, front: Ghost(0), last: Ghost(0) };
        proof {
            assert forall|b: Seq<u8>, rule: QuoteRule| #[trigger] r.wf(b, rule) by {
                reveal(fails);
            }
        }
        r
    }

    /// The bytes the scans through this memo have read.
    #[must_use]
    pub fn reads(&self) -> (r: usize)
        ensures
            r == self.work().reads,
    {
        self.reads
    }
}

/// A scan the memo does not skip starts past what the last scan read: that
/// was no further than the last token's end, or it stopped at `hi`, which is
/// not the delimiter at `start`.
proof fn lemma_not_skipped(m: Skip, b: Seq<u8>, rule: QuoteRule, start: int)
    requires
        m.wf(b, rule),
        0 <= start < b.len(),
        b[start] == rule.delim,
        m.last@ <= start,
        !(m.lo <= start < m.hi),
    ensures
        m.front@ <= start,
{
    if !(m.front@ <= m.last@) {
        assert(m.lo < m.hi);
        assert(start >= m.hi);
        assert(start != m.hi);
    }
}

/// The scan of the quoted string whose opening delimiter is at `start` of
/// `text`, under `rule`, through `memo`: the index after its closing
/// delimiter, or none when it is unclosed. It is [`quoted_ref`] from after
/// the delimiter whatever the memo says of the text, and the memo stays
/// true: a scan that fails records where, so a later start before it is not
/// scanned again. Every byte it reads is past the memo's front, which moves
/// over it (`paid` with nothing per byte of the token), so the scans of one
/// memo read each byte of the text at most once. The scans start at or after
/// the last one's token (`last`): logos calls a callback at each token's
/// start, in order, which the callback cannot state (trusted,
/// docs/internal/proofs.md). The end is after a delimiter, which is ASCII, so
/// a char boundary.
pub fn quote_end(text: &str, start: usize, rule: QuoteRule, memo: &mut Skip) -> (r: Option<usize>)
    requires
        rule.wf(),
        old(memo).wf(text.spec_bytes(), rule),
        start < text.spec_bytes().len(),
        text.spec_bytes()[start as int] == rule.delim,
        old(memo).last() <= start,
    ensures
        final(memo).wf(text.spec_bytes(), rule),
        opt(r) == closed(quoted_ref(text.spec_bytes(), rule, start as int + 1)),
        r matches Some(e) ==> start < e <= text.spec_bytes().len() && text.spec_bytes()[e - 1]
            == rule.delim && is_char_boundary(text.spec_bytes(), e as int),
        final(memo).last() == scan_end(start as int, r),
        paid(0, old(memo).work(), final(memo).work(), start as int, scan_end(start as int, r)),
{
    let b = text.as_bytes();
    let len = b.len();
    if memo.lo <= start && start < memo.hi {
        proof {
            reveal(fails);
        }
        memo.last = Ghost(start as int + 1);
        return None;
    }
    proof {
        lemma_not_skipped(*memo, b@, rule, start as int);
        lemma_quoted(b@, rule, start as int + 1);
    }
    match quoted_body(b, start + 1, rule) {
        Ok(end) => {
            proof {
                encode_utf8_valid_utf8(text@);
                lemma_ascii_char(b@, end as int - 1);
            }
            memo.reads += end - (start + 1);
            memo.front = Ghost(end as int);
            memo.last = Ghost(end as int);
            Some(end)
        },
        Err(failed) => {
            proof {
                lemma_fails_record(b@, rule, start as int, failed as int);
            }
            let read = if failed < len {
                failed + 1
            } else {
                len
            };
            memo.reads += read - (start + 1);
            memo.front = Ghost(read as int);
            memo.last = Ghost(start as int + 1);
            memo.lo = start;
            memo.hi = failed;
            None
        },
    }
}

} // verus!

impl Default for Skip {
    fn default() -> Self {
        Self::new()
    }
}

impl std::fmt::Debug for Skip {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Skip")
            .field("lo", &self.lo)
            .field("hi", &self.hi)
            .field("reads", &self.reads)
            .finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Kibana KQL's: `"`, a `\` takes any byte but a line feed.
    fn kuery() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Backslash,
            stops: ByteSet::none(),
            unescaped: ByteSet::none().with(b'\n'),
        }
    }

    /// EQL's `'`: line breaks stop it, a `\` takes any byte but a line feed.
    fn eql_single() -> QuoteRule {
        QuoteRule {
            delim: b'\'',
            escape: Escape::Backslash,
            stops: ByteSet::none().with(b'\n').with(b'\r'),
            unescaped: ByteSet::none().with(b'\n'),
        }
    }

    /// Exabeam's: a NUL stops it, a `\` takes any byte but a NUL.
    fn exabeam() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Backslash,
            stops: ByteSet::none().with(0),
            unescaped: ByteSet::none().with(0),
        }
    }

    /// Falco's: a delimiter right after a `\` does not close.
    fn falco() -> QuoteRule {
        QuoteRule {
            delim: b'"',
            escape: Escape::Prev,
            stops: ByteSet::none(),
            unescaped: ByteSet::none(),
        }
    }

    fn rules() -> [QuoteRule; 4] {
        [kuery(), eql_single(), exabeam(), falco()]
    }

    /// The scan of a body from `from`, by characters: what the rule says.
    fn plain(text: &str, from: usize, rule: QuoteRule) -> Option<usize> {
        let mut prev = None;
        let mut chars = text.get(from..)?.char_indices();
        while let Some((i, c)) = chars.next() {
            let byte = u8::try_from(c).ok();
            if rule.escape == Escape::Backslash && c == '\\' {
                match chars.next() {
                    Some((_, e)) if u8::try_from(e).is_ok_and(|e| rule.unescaped.contains(e)) => {
                        return None;
                    }
                    None => return None,
                    Some((_, e)) => prev = Some(e),
                }
                continue;
            }
            if byte.is_some_and(|c| rule.stops.contains(c)) {
                return None;
            }
            if byte == Some(rule.delim) && (rule.escape == Escape::Backslash || prev != Some('\\'))
            {
                return Some(from + i + 1);
            }
            prev = Some(c);
        }
        None
    }

    /// Every string of up to `max` of these pieces.
    fn small_strings(alphabet: &[&str], max: usize) -> Vec<String> {
        let mut all = vec![String::new()];
        let mut layer = vec![String::new()];
        for _ in 0..max {
            layer = layer
                .iter()
                .flat_map(|s| alphabet.iter().map(move |a| format!("{s}{a}")))
                .collect();
            all.extend(layer.iter().cloned());
        }
        all
    }

    #[test]
    fn a_byte_set_holds_what_it_was_given() {
        let set = ByteSet::none().with(b'\n').with(0).with(127);
        for c in 0..=255u8 {
            assert_eq!(set.contains(c), matches!(c, b'\n' | 0 | 127), "{c}");
            assert!(!ByteSet::none().contains(c));
        }
    }

    #[test]
    fn the_byte_scan_reads_what_the_character_scan_reads() {
        let alphabet = ["\"", "'", "\\", "\n", "\r", "\0", "a", "é"];
        for rule in rules() {
            for text in small_strings(&alphabet, 5) {
                for from in (0..=text.len()).filter(|i| text.is_char_boundary(*i)) {
                    let byte = quoted_body(text.as_bytes(), from, rule).ok();
                    // The character scan's `prev` starts at the opening delimiter.
                    let want = if from > 0 && text.as_bytes()[from - 1] == rule.delim {
                        plain(&text, from, rule)
                    } else {
                        byte
                    };
                    assert_eq!(byte, want, "{rule:?} {text:?} from {from}");
                }
            }
        }
    }

    #[test]
    fn the_memo_answers_as_the_scan_without_it_does() {
        let alphabet = ["\"", "'", "\\", "\n", "\0", "a", "é"];
        for rule in rules() {
            for text in small_strings(&alphabet, 6) {
                // A lexer that scans from each delimiter in turn, with one
                // memo, going on after each string it closes.
                let mut memo = Skip::new();
                let mut last = 0;
                for start in (0..text.len()).filter(|i| text.as_bytes()[*i] == rule.delim) {
                    if start < last {
                        continue;
                    }
                    let got = quote_end(&text, start, rule, &mut memo);
                    assert_eq!(
                        got,
                        quoted_body(text.as_bytes(), start + 1, rule).ok(),
                        "{rule:?} {text:?} from {start}"
                    );
                    last = got.unwrap_or(start + 1);
                }
                assert!(memo.reads() <= text.len(), "{rule:?} {text:?}");
            }
        }
    }

    #[test]
    fn an_unclosed_run_of_escaped_quotes_is_read_once() {
        let n = 100_000;
        for (rule, text) in [
            (kuery(), format!("\"{}", "\\\"".repeat(n))),
            (falco(), format!("\"{}", "\\\"".repeat(n))),
            (exabeam(), format!("\"{}\0", "\\\"".repeat(n))),
        ] {
            let mut memo = Skip::new();
            let mut start = 0;
            while start < text.len() {
                if text.as_bytes()[start] == rule.delim {
                    start = quote_end(&text, start, rule, &mut memo).unwrap_or(start + 1);
                } else {
                    start += 1;
                }
            }
            assert!(memo.reads() <= text.len(), "{rule:?}: {}", memo.reads());
        }
    }
}
