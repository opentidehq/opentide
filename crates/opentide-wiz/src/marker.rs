//! Verus: proved in #5173
//!
//! specs/platforms/wiz-1.0.md, Verification V1.
//!
//! The staging marker: the last line of a rule's description, `opentide: <uuid>`. White
//! space is Unicode's `White_Space` (`char::is_whitespace`), and a line ends at a line
//! feed.

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_white_space;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

/// The marker line of one rule. Built only from a hyphenated uuid, so it is one line that
/// ends in no white space.
#[verus_verify]
#[derive(Debug, Clone)]
pub struct Marker {
    line: Vec<char>,
}

/// `text` as chars.
#[verus_spec(v => ensures v@ == text@)]
fn chars_of(text: &str) -> Vec<char> {
    proof_decl! { let ghost t = text@; }
    let mut v: Vec<char> = Vec::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            v@ == t.take(i),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! { assert(t.take(i) =~= t); }
            return v;
        };
        v.push(c);
        proof! {
            assert(t.take(i + 1) =~= t.take(i).push(c));
            i = i + 1;
        };
    }
}

/// The char at `i` of a uuid in lower case: `None` when `c` cannot stand there.
#[expect(
    clippy::manual_range_contains,
    reason = "Verus has no specification of `RangeInclusive::contains`"
)]
#[verus_spec(r => ensures r == uuid_char(i as int, c))]
fn lower_uuid_char(i: usize, c: char) -> Option<char> {
    if i == 8 || i == 13 || i == 18 || i == 23 {
        if c == '-' { Some('-') } else { None }
    } else if ('0' <= c && c <= '9') || ('a' <= c && c <= 'f') {
        Some(c)
    } else if 'A' <= c && c <= 'F' {
        #[expect(
            clippy::cast_possible_truncation,
            reason = "c is A to F, so it fits u8"
        )]
        let lower = ((c as u32 + 32) as u8) as char;
        Some(lower)
    } else {
        None
    }
}

#[verus_verify]
impl Marker {
    /// The marker of the rule whose `metadata.uuid` is `uuid`, written in lower case;
    /// `None` when `uuid` is not the hyphenated `8-4-4-4-12` form.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some <==> is_uuid(uuid@),
            r matches Some(m) ==> m@ == marker_line(uuid@) && m.wf(),
    )]
    pub fn new(uuid: &str) -> Option<Marker> {
        let text = chars_of(uuid);
        if text.len() != 36 {
            return None;
        }
        let mut line: Vec<char> = Vec::new();
        let before = ['o', 'p', 'e', 'n', 't', 'i', 'd', 'e', ':', ' '];
        proof! { assert(before@ =~= prefix()); }
        let mut p = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                p <= 10,
                before@ == prefix(),
                line@ == prefix().take(p as int),
            decreases 10 - p,
        ))]
        while p < 10 {
            line.push(before[p]);
            proof! { assert(prefix().take(p + 1) =~= prefix().take(p as int).push(prefix()[p as int])); }
            p += 1;
        }
        proof! { assert(prefix().take(10) =~= prefix()); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                text@ == uuid@,
                text@.len() == 36,
                i <= 36,
                line@.len() == 10 + i,
                forall|k: int| 0 <= k < 10 ==> line@[k] == prefix()[k],
                forall|k: int| 0 <= k < i ==> uuid_char(k, #[trigger] text@[k]) == Some(line@[10 + k]),
            decreases 36 - i,
        ))]
        while i < 36 {
            let c = lower_uuid_char(i, text[i])?;
            line.push(c);
            i += 1;
        }
        proof! {
            assert(is_uuid(uuid@));
            assert(line@ =~= marker_line(uuid@));
            assert(line@.last() == line@[45int]);
            assert(uuid_char(35, text@[35int]) == Some(line@[45int]));
            assert forall|k: int| 0 <= k < line@.len() implies line@[k] != '\n' by {
                if k >= 10 {
                    assert(uuid_char(k - 10, text@[k - 10]) == Some(line@[k]));
                }
            }
        }
        Some(Marker { line })
    }

    /// The description deploy writes: the rule's description, trimmed, then a blank line
    /// and the marker; the marker alone when the description is blank.
    #[must_use]
    #[verus_spec(r =>
        requires self.wf(),
        ensures
            r@ == described(description@, self@),
            ends_with_line(r@, self@),
    )]
    pub fn describe(&self, description: &str) -> String {
        let text = chars_of(description);
        let end = trimmed_len(text.as_slice());
        let mut start = 0;
        proof! { assert(text@.take(end as int).skip(0) =~= text@.take(end as int)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                start <= end <= text@.len(),
                trim_front(text@.take(end as int)) == trim_front(text@.take(end as int).skip(start as int)),
            decreases end - start,
        ))]
        while start < end && text[start].is_whitespace() {
            proof! {
                assert(text@.take(end as int).skip(start as int).skip(1) =~= text@.take(end as int).skip(start + 1));
            }
            start += 1;
        }
        proof! { assert(trim_front(text@.take(end as int)) =~= text@.subrange(start as int, end as int)); }
        let mut out = String::new();
        if start < end {
            push_chars(&mut out, text.as_slice(), start, end);
            push_chars(&mut out, &['\n', '\n'], 0, 2);
        }
        push_chars(&mut out, self.line.as_slice(), 0, self.line.len());
        proof! {
            assert(self.line@.subrange(0, self.line@.len() as int) =~= self.line@);
            assert(out@ =~= described(description@, self@));
            lemma_described(description@, self@);
        }
        out
    }

    /// Whether the description's last line that is not blank, without its trailing white
    /// space, is this marker.
    #[must_use]
    #[verus_spec(r =>
        requires self.wf(),
        ensures r == ends_with_line(description@, self@),
    )]
    pub fn has_marker(&self, description: &str) -> bool {
        let text = chars_of(description);
        let n = trimmed_len(text.as_slice());
        let m = self.line.len();
        if m > n {
            return false;
        }
        let start = n - m;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= m,
                start + m == n,
                n <= text@.len(),
                text@ == description@,
                n == trimmed(description@),
                0 < m,
                m == self.line@.len(),
                forall|j: int| 0 <= j < i ==> text@[start + j] == self.line@[j],
            decreases m - i,
        ))]
        while i < m {
            if text[start + i] != self.line[i] {
                proof! {
                    assert(description@.subrange(start as int, n as int)[i as int] == text@[start + i]);
                    assert(description@.subrange(start as int, n as int) != self@);
                }
                return false;
            }
            i += 1;
        }
        proof! { assert(text@.subrange(start as int, n as int) =~= self.line@); }
        start == 0 || text[start - 1] == '\n'
    }
}

/// The length of `text` without its trailing white space.
#[verus_spec(n =>
    ensures
        n <= text@.len(),
        n == trimmed(text@),
)]
fn trimmed_len(text: &[char]) -> usize {
    let mut n = text.len();
    proof! { assert(text@.take(n as int) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= text@.len(),
            trimmed(text@) == trimmed(text@.take(n as int)),
        decreases n,
    ))]
    while n > 0 && text[n - 1].is_whitespace() {
        proof! { assert(text@.take(n as int).drop_last() =~= text@.take(n - 1)); }
        n -= 1;
    }
    n
}

/// Appends `chars[from..to]`.
#[verus_spec(
    requires from <= to <= chars@.len(),
    ensures final(out)@ == old(out)@ + chars@.subrange(from as int, to as int),
)]
fn push_chars(out: &mut String, chars: &[char], from: usize, to: usize) {
    let mut i = from;
    proof! { assert(out@ =~= old(out)@ + chars@.subrange(from as int, from as int)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= chars@.len(),
            out@ == old(out)@ + chars@.subrange(from as int, i as int),
        decreases to - i,
    ))]
    while i < to {
        out.push(chars[i]);
        proof! {
            assert(chars@.subrange(from as int, i + 1) =~= chars@.subrange(from as int, i as int).push(chars@[i as int]));
        }
        i += 1;
    }
}

verus! {

/// `opentide: `.
pub open spec fn prefix() -> Seq<char> {
    seq!['o', 'p', 'e', 'n', 't', 'i', 'd', 'e', ':', ' ']
}

/// The char a uuid writes in lower case at `i`, when `c` can stand there.
pub open spec fn uuid_char(i: int, c: char) -> Option<char> {
    if i == 8 || i == 13 || i == 18 || i == 23 {
        if c == '-' {
            Some('-')
        } else {
            None
        }
    } else if ('0' <= c <= '9') || ('a' <= c <= 'f') {
        Some(c)
    } else if 'A' <= c <= 'F' {
        Some(((c as u32 + 32) as u8) as char)
    } else {
        None
    }
}

/// `8-4-4-4-12` hex digits, in either case.
pub open spec fn is_uuid(s: Seq<char>) -> bool {
    s.len() == 36 && forall|i: int| 0 <= i < 36 ==> uuid_char(i, #[trigger] s[i]) is Some
}

/// `opentide: ` and the uuid in lower case.
pub open spec fn marker_line(uuid: Seq<char>) -> Seq<char> {
    prefix() + Seq::new(36, |i: int| uuid_char(i, uuid[i])->Some_0)
}

/// The length without trailing white space.
pub open spec fn trimmed(d: Seq<char>) -> nat
    decreases d.len(),
{
    if d.len() == 0 {
        0
    } else if is_white_space(d.last()) {
        trimmed(d.drop_last())
    } else {
        d.len()
    }
}

/// Without leading white space.
pub open spec fn trim_front(d: Seq<char>) -> Seq<char>
    decreases d.len(),
{
    if d.len() > 0 && is_white_space(d[0]) {
        trim_front(d.skip(1))
    } else {
        d
    }
}

/// "The description's last line that is not blank, without its trailing white space,
/// equals `line`" (V1), for a `line` with no line feed that ends in no white space: the
/// trimmed description ends with `line`, which starts it or follows a line feed.
pub open spec fn ends_with_line(d: Seq<char>, line: Seq<char>) -> bool {
    let n = trimmed(d) as int;
    &&& 0 < line.len() <= n
    &&& d.subrange(n - line.len(), n) == line
    &&& n == line.len() || d[n - line.len() - 1] == '\n'
}

/// The rule's description, trimmed, a blank line and the marker.
pub open spec fn described(description: Seq<char>, line: Seq<char>) -> Seq<char> {
    let text = trim_front(description.take(trimmed(description) as int));
    if text.len() == 0 {
        line
    } else {
        text + seq!['\n', '\n'] + line
    }
}

impl View for Marker {
    type V = Seq<char>;

    closed spec fn view(&self) -> Seq<char> {
        self.line@
    }
}

impl Marker {
    /// One line that ends in no white space.
    pub open spec fn wf(&self) -> bool {
        &&& self@.len() > 0
        &&& !is_white_space(self@.last())
        &&& forall|k: int| 0 <= k < self@.len() ==> #[trigger] self@[k] != '\n'
    }
}

/// The round trip: what deploy writes carries the marker.
proof fn lemma_described(description: Seq<char>, line: Seq<char>)
    requires
        line.len() > 0,
        !is_white_space(line.last()),
    ensures
        ends_with_line(described(description, line), line),
{
    let d = described(description, line);
    assert(d.last() == line.last());
    assert(trimmed(d) == d.len());
    assert(d.subrange(d.len() - line.len(), d.len() as int) =~= line);
    let text = trim_front(description.take(trimmed(description) as int));
    if text.len() > 0 {
        assert(d[d.len() - line.len() - 1] == '\n');
    }
}

} // verus!
