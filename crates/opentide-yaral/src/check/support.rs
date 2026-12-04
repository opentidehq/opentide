//! The yara-l-1.0 facts the checks share: section order and profiles,
//! Google's limits, durations, near-miss suggestions and RE2 patterns. None of
//! it reads a tree.

use crate::Profile;
use vstd::prelude::*;

/// Section order of yara-l-1.0 "Sections"; `select` and `unselect` share 12.
pub(crate) fn section_rank(name: &str) -> u8 {
    match name {
        "meta" => 1,
        "setup" => 2,
        "events" => 3,
        "match" => 4,
        "outcome" => 5,
        "condition" => 6,
        "options" => 7,
        "export" => 8,
        "dedup" => 9,
        "order" => 10,
        "limit" => 11,
        _ => 12,
    }
}

pub(crate) fn in_profile(name: &str, profile: Profile) -> bool {
    match profile {
        Profile::Rule => matches!(
            name,
            "meta" | "setup" | "events" | "match" | "outcome" | "condition" | "options" | "export"
        ),
        // `meta` is optional in a search and ignored (getting-started).
        Profile::Search => !matches!(name, "setup" | "options"),
    }
}

/// The most `in` statements of each kind (total, regex, cidr).
pub(crate) fn reference_limits(profile: Profile) -> (usize, usize, usize) {
    match profile {
        Profile::Rule => (10, 5, 5),
        Profile::Search => (7, 4, 2),
    }
}

pub(crate) const MAX_OUTCOMES: usize = 20;

/// A search's grouped fields: aliases for groups of UDM fields
/// (search-syntax-reference, "Search grouped fields").
pub(crate) const GROUPED_FIELDS: &[&str] = &[
    "domain",
    "email",
    "file_path",
    "hash",
    "hostname",
    "ip",
    "namespace",
    "process_id",
    "user",
];
pub(crate) const DAY: u64 = 24 * 60;

/// An integer literal's value (`INTEGER` is a run of ASCII digits). One too
/// large for `u64` is `u64::MAX`, past every limit, as a duration's minutes
/// saturate: it read as no number, and a caller's default then passed it
/// (#2601). `None` for any other text.
pub(crate) fn integer(text: &str) -> Option<u64> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some(text.parse().unwrap_or(u64::MAX))
}

/// A duration's minutes, and its unit.
pub(crate) fn duration(text: &str) -> Option<(u64, &str)> {
    // ASCII digits: as many bytes as characters.
    let digits = text.bytes().take_while(u8::is_ascii_digit).count();
    let (amount, unit) = text.split_at_checked(digits)?;
    let amount: u64 = amount.parse().ok()?;
    let per = match unit {
        "s" => return Some((amount / 60, unit)),
        "m" => 1,
        "h" => 60,
        "d" => DAY,
        "w" => 7 * DAY,
        "mo" => 30 * DAY,
        _ => return Some((0, unit)),
    };
    Some((amount.saturating_mul(per), unit))
}

pub(crate) fn format_minutes(minutes: u64) -> String {
    if minutes.is_multiple_of(DAY) && minutes >= 7 * DAY {
        format!("{}d", minutes / DAY)
    } else if minutes.is_multiple_of(60) {
        format!("{}h", minutes / 60)
    } else {
        format!("{minutes}m")
    }
}

/// The closest of `candidates` to `name`, within two edits, by the shared
/// rule ([`opentide_core::suggest`]).
pub(crate) fn closest<'a>(
    name: &str,
    candidates: impl Iterator<Item = &'a str>,
) -> Option<&'a str> {
    opentide_core::suggest::closest_within(name, candidates, 2)
}

verus! {

// The rewrite of an RE2 pattern for `regex-syntax` is proved with Verus
// (#2647, `.agents/skills/verus/SKILL.md`), over the pattern's characters:
// no pattern panics it (every index stays inside the pattern, every count
// fits, and each step moves the cursor forward, a character at a time, so
// always onto a char boundary of the text), and the output is the pattern
// rewritten piece by piece (`rewrites`), so every character is kept.

/// Whether `regex-syntax` escapes `c` as a literal: uninterpreted in the
/// proof (`regex_syntax::is_meta_character` is the edge), which holds for
/// any answer.
pub uninterp spec fn meta(c: char) -> bool;

/// `regex_syntax::is_meta_character`.
#[verifier::external_body]
fn is_meta(c: char) -> (r: bool)
    ensures
        r == meta(c),
{
    regex_syntax::is_meta_character(c)
}

/// The lower-case hex digit of `d`, below 16.
pub open spec fn hex_digit(d: nat) -> char {
    if d < 10 {
        ((48 + d) as u8) as char
    } else {
        ((87 + d) as u8) as char
    }
}

/// The lower-case hex digits of `v`, without leading zeros.
pub open spec fn hex_digits(v: nat) -> Seq<char>
    decreases v,
{
    if v < 16 {
        seq![hex_digit(v)]
    } else {
        hex_digits(v / 16).push(hex_digit(v % 16))
    }
}

/// `\x{H}`: the code point `v` as the `regex` crate reads it, `H` its
/// lower-case hex digits.
pub open spec fn hex(v: nat) -> Seq<char> {
    seq!['\\', 'x', '{'] + hex_digits(v) + seq!['}']
}

/// An octal digit.
pub open spec fn is_octal(c: char) -> bool {
    matches!(c, '0'..='7')
}

/// The value of octal digits, the most significant first.
pub open spec fn octal(digits: Seq<char>) -> nat
    decreases digits.len(),
{
    if digits.len() == 0 {
        0
    } else {
        octal(digits.drop_last()) * 8 + (digits.last() as u32 - 48) as nat
    }
}

/// An octal escape RE2 reads: a backslash and one to three octal digits that
/// are `\0`, or two or three of them (a single non-zero digit is a
/// backreference, which RE2 refuses).
pub open spec fn is_octal_escape(piece: Seq<char>) -> bool {
    &&& 2 <= piece.len() <= 4
    &&& piece[0] == '\\'
    &&& forall|k: int| 1 <= k < piece.len() ==> is_octal(#[trigger] piece[k])
    &&& piece[1] == '0' || piece.len() > 2
}

/// `q` as `regex_syntax::escape` writes it: each character as itself, or
/// after a backslash when it is a meta character.
pub open spec fn escaped(q: Seq<char>) -> Seq<char>
    decreases q.len(),
{
    if q.len() == 0 {
        Seq::empty()
    } else {
        escaped(q.drop_last()) + if meta(q.last()) {
            seq!['\\', q.last()]
        } else {
            seq![q.last()]
        }
    }
}

/// What the rewrite writes for a piece of the pattern: the piece as written;
/// a `{` that starts no repetition after a backslash; an escaped `/` as the
/// `/`; an octal escape as the code point it names (`\012` as `\x{a}`); a
/// quoted run (`\Q`, the characters, and `\E` unless the pattern ends first)
/// as the characters, escaped; and the any-byte `\C` as `.`, which
/// `regex-syntax` has no escape for.
pub open spec fn renders(piece: Seq<char>, out: Seq<char>) -> bool {
    ||| out == piece
    ||| piece == seq!['{'] && out == seq!['\\', '{']
    ||| piece == seq!['\\', '/'] && out == seq!['/']
    ||| piece == seq!['\\', 'C'] && out == seq!['.']
    ||| is_octal_escape(piece) && out == hex(octal(piece.drop_first()))
    ||| exists|q: Seq<char>|
        (piece == seq!['\\', 'Q'] + q || piece == seq!['\\', 'Q'] + q + seq!['\\', 'E'])
            && #[trigger] escaped(q) == out
}

/// The pieces `ps`, one after the other.
pub open spec fn concat(ps: Seq<Seq<char>>) -> Seq<char>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        concat(ps.drop_last()) + ps.last()
    }
}

/// `out` is `pattern` rewritten piece by piece: the pieces `ps` make up the
/// pattern, and `os`, what the rewrite writes for each, the output.
pub open spec fn rewritten_by(
    ps: Seq<Seq<char>>,
    os: Seq<Seq<char>>,
    pattern: Seq<char>,
    out: Seq<char>,
) -> bool {
    &&& ps.len() == os.len()
    &&& concat(ps) == pattern
    &&& concat(os) == out
    &&& forall|k: int| 0 <= k < ps.len() ==> renders(#[trigger] ps[k], os[k])
}

/// `out` is `pattern` rewritten, piece by piece (`renders`): every character
/// of the pattern is kept, as itself, after a backslash, or as the code point
/// an octal escape names, but for `\Q`, `\E` and `\C`.
pub open spec fn rewrites(pattern: Seq<char>, out: Seq<char>) -> bool {
    exists|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger] rewritten_by(ps, os, pattern, out)
}

/// The empty pattern is the empty output.
proof fn lemma_rewrites_empty()
    ensures
        rewrites(Seq::empty(), Seq::empty()),
{
    let ps = Seq::<Seq<char>>::empty();
    assert(rewritten_by(ps, ps, Seq::empty(), Seq::empty()));
}

/// A rewritten pattern and one more piece, rendered.
proof fn lemma_rewrites_step(pattern: Seq<char>, out: Seq<char>, piece: Seq<char>, o: Seq<char>)
    requires
        rewrites(pattern, out),
        renders(piece, o),
    ensures
        rewrites(pattern + piece, out + o),
{
    let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>|
        #[trigger] rewritten_by(ps, os, pattern, out);
    let (ps2, os2) = (ps.push(piece), os.push(o));
    assert(ps2.drop_last() =~= ps);
    assert(os2.drop_last() =~= os);
    assert forall|k: int| 0 <= k < ps2.len() implies renders(#[trigger] ps2[k], os2[k]) by {
        if k < ps.len() {
            assert(ps2[k] == ps[k] && os2[k] == os[k]);
        }
    }
    assert(rewritten_by(ps2, os2, pattern + piece, out + o));
}

/// The rewrite of `chars[..i]` and the piece `chars[i..j]`, rendered as `o`.
proof fn lemma_piece(chars: Seq<char>, i: int, j: int, out: Seq<char>, o: Seq<char>)
    requires
        0 <= i <= j <= chars.len(),
        rewrites(chars.take(i), out),
        renders(chars.subrange(i, j), o),
    ensures
        rewrites(chars.take(j), out + o),
{
    lemma_rewrites_step(chars.take(i), out, chars.subrange(i, j), o);
    assert(chars.take(i) + chars.subrange(i, j) =~= chars.take(j));
}

/// The lower-case hex digit of `d`.
#[expect(clippy::cast_possible_truncation, reason = "`d < 16`")]
fn hex_digit_of(d: u32) -> (c: char)
    requires
        d < 16,
    ensures
        c == hex_digit(d as nat),
{
    let b: u8 = if d < 10 {
        48 + d as u8
    } else {
        87 + d as u8
    };
    b as char
}

/// Appends the hex digits of `v`.
fn push_hex_digits(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex_digits(v as nat),
    decreases v,
{
    if v >= 16 {
        push_hex_digits(out, v / 16);
    }
    out.push(hex_digit_of(v % 16));
    proof {
        assert(out@ =~= old(out)@ + hex_digits(v as nat));
    };
}

/// Appends `\x{h}`, `v` in lower-case hex.
fn push_hex(out: &mut String, v: u32)
    ensures
        final(out)@ == old(out)@ + hex(v as nat),
{
    out.push('\\');
    out.push('x');
    out.push('{');
    push_hex_digits(out, v);
    out.push('}');
    assert(out@ =~= old(out)@ + hex(v as nat));
}

/// Whether every character of `chars[from..to]` is an ASCII digit.
fn all_digits(chars: &[char], from: usize, to: usize) -> bool
    requires
        to <= chars@.len(),
{
    let mut k = from;
    while k < to
        invariant
            to <= chars@.len(),
        decreases to - k,
    {
        if !chars[k].is_ascii_digit() {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether the `{` at `at` starts a repetition: a count, then a `}`, or a
/// count, a `,` and a count that may be empty (`{2}`, `{2,}`, `{2,5}`).
fn is_repetition(chars: &[char], at: usize) -> bool
    requires
        at < chars@.len(),
{
    let n = chars.len();
    let from = at + 1;
    let mut close = from;
    while close < n && chars[close] != '}'
        invariant
            from <= close <= n,
            n == chars@.len(),
        decreases n - close,
    {
        close += 1;
    }
    if close >= n {
        return false;
    }
    let mut comma = from;
    while comma < close && chars[comma] != ','
        invariant
            from <= comma <= close <= n,
            n == chars@.len(),
        decreases close - comma,
    {
        comma += 1;
    }
    if comma < close {
        comma > from && all_digits(chars, from, comma) && all_digits(chars, comma + 1, close)
    } else {
        close > from && all_digits(chars, from, close)
    }
}

/// Appends `chars[from..to]`, escaped.
fn push_escaped(out: &mut String, chars: &[char], from: usize, to: usize)
    requires
        from <= to <= chars@.len(),
    ensures
        final(out)@ == old(out)@ + escaped(chars@.subrange(from as int, to as int)),
{
    let mut k = from;
    while k < to
        invariant
            from <= k <= to <= chars@.len(),
            out@ == old(out)@ + escaped(chars@.subrange(from as int, k as int)),
        decreases to - k,
    {
        let c = chars[k];
        if is_meta(c) {
            out.push('\\');
        }
        out.push(c);
        k += 1;
        proof {
            let sub = chars@.subrange(from as int, k as int);
            assert(sub.drop_last() =~= chars@.subrange(from as int, k as int - 1));
            assert(sub.last() == c);
            assert(out@ =~= old(out)@ + escaped(sub));
        };
    }
}

/// The octal digits that follow the backslash at `at`, at most three.
fn octal_digits(chars: &[char], at: usize) -> (r: usize)
    requires
        at + 1 <= chars@.len(),
    ensures
        r <= 3,
        at + 1 + r <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        r < 3 && at + 1 + r < chars@.len() ==> !is_octal(chars@[at as int + 1 + r as int]),
{
    let n = chars.len();
    let mut r = 0;
    while r < 3 && at + 1 + r < n && chars[at + 1 + r] >= '0' && chars[at + 1 + r] <= '7'
        invariant
            r <= 3,
            at + 1 + r <= n,
            n == chars@.len(),
            forall|k: int| at + 1 <= k < at + 1 + r ==> is_octal(#[trigger] chars@[k]),
        decreases 3 - r,
    {
        r += 1;
    }
    r
}

/// The value of the `count` octal digits that follow the backslash at `at`.
fn octal_value(chars: &[char], at: usize, count: usize) -> (v: u32)
    requires
        count <= 3,
        at + 1 + count <= chars@.len(),
        forall|k: int| at + 1 <= k < at + 1 + count ==> is_octal(#[trigger] chars@[k]),
    ensures
        v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + count as int)),
        v < 512,
{
    #[cfg_attr(
        not(verus_keep_ghost),
        expect(unused_variables, reason = "ghost: the proof reads `n`, a build erases it")
    )]
    let n = chars.len();
    let mut v: u32 = 0;
    let mut k = 0;
    while k < count
        invariant
            n == chars@.len(),
            k <= count <= 3,
            at + 1 + count <= chars@.len(),
            forall|j: int| at + 1 <= j < at + 1 + count ==> is_octal(#[trigger] chars@[j]),
            v as nat == octal(chars@.subrange(at as int + 1, at as int + 1 + k as int)),
            k == 0 ==> v == 0,
            k == 1 ==> v < 8,
            k == 2 ==> v < 64,
            k == 3 ==> v < 512,
        decreases count - k,
    {
        proof {
            assert(is_octal(chars@[(at + 1 + k) as int]));
        }
        let digit = chars[at + 1 + k] as u32 - 48;
        v = v * 8 + digit;
        k += 1;
        proof {
            let sub = chars@.subrange(at as int + 1, at as int + 1 + k as int);
            assert(sub.drop_last() =~= chars@.subrange(at as int + 1, at as int + k as int));
        };
    }
    v
}

/// The rewrite of the pattern `chars` into `out`, a character at a time: a
/// `{` that does not start a repetition is a literal in RE2 and must be
/// escaped here; RE2's octal escapes, `\Q…\E` quotes and any-byte `\C` are
/// written as `regex-syntax` reads them. Every step moves the cursor past
/// the piece it writes, so the scan ends, and no index leaves the pattern.
#[expect(clippy::too_many_lines, reason = "one branch per piece of RE2's syntax")]
fn rust_pattern(chars: &[char], out: &mut String)
    requires
        old(out)@ == Seq::<char>::empty(),
    ensures
        rewrites(chars@, final(out)@),
{
    let n = chars.len();
    let mut i = 0;
    let mut class = false;
    proof {
        lemma_rewrites_empty();
        assert(chars@.take(0) =~= Seq::<char>::empty());
    }
    while i < n
        invariant
            i <= n,
            n == chars@.len(),
            rewrites(chars@.take(i as int), out@),
        decreases n - i,
    {
        let c = chars[i];
        let ghost before = out@;
        if c == '\\' && i + 1 < n {
            let next = chars[i + 1];
            let digits = octal_digits(chars, i);
            if digits > 0 && (next == '0' || digits > 1) {
                let value = octal_value(chars, i, digits);
                push_hex(out, value);
                proof {
                    let piece = chars@.subrange(i as int, i as int + 1 + digits as int);
                    assert(piece.drop_first() =~= chars@.subrange(
                        i as int + 1,
                        i as int + 1 + digits as int,
                    ));
                    assert(piece[0] == '\\');
                    assert(piece[1] == chars@[i as int + 1]);
                    assert forall|k: int| 1 <= k < piece.len() implies is_octal(
                        #[trigger] piece[k],
                    ) by {
                        assert(piece[k] == chars@[i as int + k]);
                    }
                    assert(is_octal_escape(piece));
                    let o = hex(octal(piece.drop_first()));
                    assert(out@ =~= before + o);
                    lemma_piece(chars@, i as int, i as int + 1 + digits as int, before, o);
                }
                i += 1 + digits;
                continue ;
            }
            if next == 'Q' {
                // The quoted run ends at the first `\E`, or at the end.
                let mut k = i + 2;
                while n - k > 1 && !(chars[k] == '\\' && chars[k + 1] == 'E')
                    invariant
                        i + 2 <= k <= n,
                        n == chars@.len(),
                    decreases n - k,
                {
                    k += 1;
                }
                let found = n - k > 1;
                let quoted_end = if found { k } else { n };
                let end = if found { k + 2 } else { n };
                push_escaped(out, chars, i + 2, quoted_end);
                proof {
                    let piece = chars@.subrange(i as int, end as int);
                    let q = chars@.subrange(i as int + 2, quoted_end as int);
                    assert(chars@[i as int] == '\\');
                    assert(chars@[i as int + 1] == 'Q');
                    if found {
                        assert(chars@[k as int] == '\\' && chars@[k as int + 1] == 'E');
                        assert(piece =~= seq!['\\', 'Q'] + q + seq!['\\', 'E']);
                    } else {
                        assert(piece =~= seq!['\\', 'Q'] + q);
                    }
                    let o = escaped(q);
                    assert(out@ =~= before + o);
                    assert(renders(piece, o));
                    lemma_piece(chars@, i as int, end as int, before, o);
                }
                i = end;
                continue ;
            }
            if next == 'C' {
                out.push('.');
                proof {
                    let piece = chars@.subrange(i as int, i as int + 2);
                    assert(piece =~= seq!['\\', 'C']);
                    assert(out@ =~= before + seq!['.']);
                    lemma_piece(chars@, i as int, i as int + 2, before, seq!['.']);
                }
                i += 2;
                continue ;
            }
            if next == '/' {
                // `\/` is a literal slash in a YARA-L regex literal.
                out.push('/');
                proof {
                    let piece = chars@.subrange(i as int, i as int + 2);
                    assert(piece =~= seq!['\\', '/']);
                    assert(out@ =~= before + seq!['/']);
                    lemma_piece(chars@, i as int, i as int + 2, before, seq!['/']);
                }
                i += 2;
                continue ;
            }
            out.push('\\');
            out.push(next);
            proof {
                let piece = chars@.subrange(i as int, i as int + 2);
                assert(piece =~= seq!['\\', next]);
                assert(out@ =~= before + piece);
                lemma_piece(chars@, i as int, i as int + 2, before, piece);
            }
            i += 2;
            continue ;
        }
        if c == '[' {
            class = true;
        } else if c == ']' {
            class = false;
        } else if c == '{' && !class && !is_repetition(chars, i) {
            out.push('\\');
            out.push('{');
            proof {
                let piece = chars@.subrange(i as int, i as int + 1);
                assert(piece =~= seq!['{']);
                assert(out@ =~= before + seq!['\\', '{']);
                lemma_piece(chars@, i as int, i as int + 1, before, seq!['\\', '{']);
            }
            i += 1;
            continue ;
        }
        out.push(c);
        proof {
            let piece = chars@.subrange(i as int, i as int + 1);
            assert(piece =~= seq![c]);
            assert(out@ =~= before + piece);
            lemma_piece(chars@, i as int, i as int + 1, before, piece);
        }
        i += 1;
    }
    proof {
        assert(chars@.take(n as int) =~= chars@);
    };
}

} // verus!

/// An RE2 pattern as Rust's `regex-syntax` reads it: a `{` that does not
/// start a repetition is a literal in RE2 and must be escaped here
/// (`rust_pattern`, proved: it steps a character at a time).
fn as_rust_pattern(pattern: &str) -> String {
    let chars: Vec<char> = pattern.chars().collect();
    let mut out = String::with_capacity(pattern.len() + 4);
    rust_pattern(&chars, &mut out);
    out
}

/// Why RE2 refuses `pattern`, if it does.
pub(crate) fn regex_problem(pattern: &str) -> Option<String> {
    let rust = as_rust_pattern(pattern);
    regex_syntax::ParserBuilder::new()
        .build()
        .parse(&rust)
        .err()
        .map(|e| {
            let text = e.to_string();
            text.lines()
                .rev()
                .find(|l| l.starts_with("error:"))
                .map_or(text.clone(), |l| {
                    l.trim_start_matches("error:").trim().to_string()
                })
        })
}

/// A pattern that starts with `.*` and has no anchor.
pub(crate) fn leading_wildcard(pattern: &str) -> bool {
    let mut p = pattern;
    // Inline flags first: `(?i).*x`.
    while let Some(rest) = p.strip_prefix("(?") {
        match rest.split_once(')') {
            Some((flags, after)) if flags.chars().all(|c| c.is_ascii_alphabetic() || c == '-') => {
                p = after;
            }
            _ => break,
        }
    }
    p.starts_with(".*")
}

impl Profile {
    pub(crate) fn noun(self) -> &'static str {
        match self {
            Profile::Rule => "rule",
            Profile::Search => "search",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn near_misses_within_two_edits_are_suggested() {
        let names = ["principal", "target", "src", "network"];
        // One and two edits, a swapped pair one edit.
        assert_eq!(closest("princpal", names.into_iter()), Some("principal"));
        assert_eq!(closest("targte", names.into_iter()), Some("target"));
        assert_eq!(closest("netwrk", names.into_iter()), Some("network"));
        // Ties go to the best-matching start, then the first in order.
        assert_eq!(closest("ab", ["ac", "ad"].into_iter()), Some("ac"));
        assert_eq!(closest("ab", ["ad", "ac"].into_iter()), Some("ac"));
        // Too far: nothing.
        assert_eq!(closest("hostname", names.into_iter()), None);
    }

    #[test]
    fn helpers_read_multi_byte_text() {
        assert_eq!(duration("5é😀"), Some((0, "é😀")));
        assert_eq!(duration("é"), None);
        assert_eq!(duration("2h"), Some((120, "h")));
        assert_eq!(as_rust_pattern("é{😀}"), r"é\{😀}");
        assert_eq!(as_rust_pattern("é{2,3}😀"), "é{2,3}😀");
        assert_eq!(as_rust_pattern(r"\é\😀\/"), r"\é\😀/");
        assert_eq!(as_rust_pattern(r"\Qé😀\Eé"), "é😀é");
        assert_eq!(as_rust_pattern(r"\Qé😀"), "é😀");
        assert_eq!(as_rust_pattern(r"\012é"), r"\x{a}é");
        for pattern in ["é😀", r"(?é).*", r"\é\", r"\Q😀\", "{é", "é{😀,é}"] {
            for (i, _) in pattern.char_indices() {
                let _ = regex_problem(pattern.get(i..).unwrap());
                let _ = leading_wildcard(pattern.get(i..).unwrap());
            }
        }
        assert!(leading_wildcard("(?i).*é"));
        assert!(!leading_wildcard("(?é).*"));
    }

    /// The rewrite as it was before the proof (#2647): bytes, `cut` and
    /// `utf8_extra`, a byte at a time.
    fn as_rust_pattern_as_before(pattern: &str) -> String {
        use crate::cut;
        let bytes = pattern.as_bytes();
        let mut out = String::with_capacity(pattern.len() + 4);
        let mut i = 0;
        let mut class = false;
        while i < bytes.len() {
            let c = bytes[i];
            if c == b'\\' && i + 1 < bytes.len() {
                let next = bytes[i + 1];
                // RE2 octal escapes: `\0`, or two or three octal digits (`\12`).
                // A single non-zero digit is a backreference, which RE2 refuses.
                let octal = bytes[i + 1..]
                    .iter()
                    .take(3)
                    .take_while(|b| (b'0'..=b'7').contains(b))
                    .count();
                if octal > 0 && (next == b'0' || octal > 1) {
                    let digits = cut(pattern, i + 1, i + 1 + octal);
                    let value = u32::from_str_radix(digits, 8).unwrap_or(0);
                    out.push_str(&format!("\\x{{{value:x}}}"));
                    i += 1 + octal;
                    continue;
                }
                // RE2 `\Q…\E` quotes a literal run (to `\E` or the end).
                if next == b'Q' {
                    let rest = cut(pattern, i + 2, pattern.len());
                    let (quoted, consumed) = match rest.split_once("\\E") {
                        Some((quoted, _)) => (quoted, quoted.len() + 2),
                        None => (rest, rest.len()),
                    };
                    out.push_str(&regex_syntax::escape(quoted));
                    i += 2 + consumed;
                    continue;
                }
                // RE2 `\C` is any byte; only the pattern's validity is checked here.
                if next == b'C' {
                    out.push('.');
                    i += 2;
                    continue;
                }
                // `\/` is a literal slash in a YARA-L regex literal.
                if next == b'/' {
                    out.push('/');
                } else {
                    out.push_str(cut(pattern, i, i + 2 + utf8_extra_as_before(bytes[i + 1])));
                    i += utf8_extra_as_before(bytes[i + 1]);
                }
                i += 2;
                continue;
            }
            if c == b'[' {
                class = true;
            } else if c == b']' {
                class = false;
            } else if c == b'{' && !class {
                let rest = cut(pattern, i + 1, pattern.len());
                let repetition = rest.split_once('}').is_some_and(|(inside, _)| {
                    let (lo, hi) = inside.split_once(',').unwrap_or((inside, "0"));
                    !lo.is_empty()
                        && lo.bytes().all(|b| b.is_ascii_digit())
                        && hi.bytes().all(|b| b.is_ascii_digit())
                });
                if !repetition {
                    out.push_str("\\{");
                    i += 1;
                    continue;
                }
            }
            let len = 1 + utf8_extra_as_before(c);
            out.push_str(cut(pattern, i, i + len));
            i += len;
        }
        out
    }

    fn utf8_extra_as_before(first: u8) -> usize {
        match first {
            0xF0..=0xFF => 3,
            0xE0..=0xEF => 2,
            0xC0..=0xDF => 1,
            _ => 0,
        }
    }

    #[test]
    fn the_proved_rewrite_is_the_byte_rewrite() {
        let alphabet = [
            "\\", "Q", "E", "C", "/", "0", "1", "7", "8", "{", "}", ",", "[", "]", "2", "a", "é",
            "😀",
        ];
        let mut patterns = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            let mut next = Vec::new();
            for p in &frontier {
                for a in alphabet {
                    next.push(format!("{p}{a}"));
                }
            }
            patterns.extend(next.iter().cloned());
            frontier = next;
        }
        for pattern in &patterns {
            assert_eq!(
                as_rust_pattern(pattern),
                as_rust_pattern_as_before(pattern),
                "{pattern:?}"
            );
        }
    }

    #[test]
    fn re2_patterns() {
        assert!(regex_problem(r"\\(winword|excel)\.exe$").is_none());
        assert!(regex_problem(r"a{").is_none());
        assert!(regex_problem(r"\{[0-9]+}").is_none());
        assert!(regex_problem(r"a/b\/c").is_none());
        assert!(regex_problem(r"(a").is_some());
        assert!(regex_problem(r"(?=a)").is_some());
        assert!(regex_problem(r"\1").is_some());
        assert!(regex_problem(r"\0").is_none());
        assert!(regex_problem(r"\012x").is_none());
        // RE2 quoting and the any-byte escape (regex-syntax has neither).
        assert!(regex_problem(r"\Q.exe\E$").is_none());
        assert!(regex_problem(r"\Qa(b").is_none());
        assert!(regex_problem(r"a\Cb").is_none());
    }

    #[test]
    fn leading_wildcards() {
        assert!(leading_wildcard(".*evil"));
        assert!(leading_wildcard("(?i).*evil"));
        assert!(!leading_wildcard("^.*evil"));
        assert!(!leading_wildcard("evil.*"));
    }

    #[test]
    fn durations() {
        assert_eq!(duration("30m"), Some((30, "m")));
        assert_eq!(duration("2d"), Some((2 * DAY, "d")));
        assert_eq!(duration("10x"), Some((0, "x")));
        assert_eq!(integer("42"), Some(42));
        assert_eq!(integer("99999999999999999999"), Some(u64::MAX));
        assert_eq!(integer("+4"), None);
        assert_eq!(integer(""), None);
        assert_eq!(format_minutes(14 * DAY), "14d");
        assert_eq!(format_minutes(72 * 60), "72h");
    }
}
