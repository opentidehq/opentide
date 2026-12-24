//! YARA text, as the HarfangLab compiler (opentide-compile) and the language
//! server's assembled rule (opentide-analysis) both write it: one copy, so the
//! payload a deploy sends and the rule the editor checks cannot drift apart.
//!
//! Proved with Verus (#2606, `.agents/skills/verus/SKILL.md`): for every text,
//! [`escape_string`] writes `escaped`, which is a well-formed string body
//! (`yara_body`: no raw control character, no `"` or `\` that is not an
//! escape) and which YARA reads back (`yara_unescape`) as the text without
//! its `\r` (`drop_cr`) (`cargo xtask verify`). A normal build erases the
//! specs and proofs. [`escape_runs`] is the same text run by run (#4732), and
//! says which byte of the text each byte written comes from (`places`).

use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
use crate::text::hex_digit;
use crate::{char_len_utf8, text::hex_digit_exec};
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    char_boundary, char_utf8_len, chars_within, lemma_ascii_lengths, lemma_char_lengths,
    lemma_encode_utf8_len, lemma_encode_utf8_take, lemma_prefix_boundary, lemma_prefix_monotonic,
    lemma_prefix_strict, utf8_len,
};
#[cfg(verus_keep_ghost)]
use vstd::std_specs::char::is_ascii_control;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{encode_utf8, encode_utf8_concat};

/// `text` as the inside of a YARA string literal (a `meta` value):
/// `\` and `"` escaped, `\n` and `\t` as those escapes, and every other ASCII
/// control character as `\xNN`, so no raw control character reaches the
/// rule (#1939). A `\r` is dropped, as `escape_yara_string` dropped it, so its
/// payload does not change, and the same text with CRLF or LF line endings
/// writes the same rule.
/// Characters outside ASCII are kept as they are (YARA reads UTF-8).
#[must_use]
#[verus_spec(out =>
    ensures
        out@ == escaped(text@),
        yara_body(out@),
        yara_unescape(out@) == drop_cr(text@),
)]
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
pub fn escape_string(text: &str) -> String {
    proof_decl! { let ghost t = text@; }
    let mut out = String::new();
    let mut chars = text.chars();
    proof_decl! { let ghost mut i: int = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= t.len(),
            chars.remaining() == t.skip(i),
            out@ == escaped(t.take(i)),
            yara_body(out@),
            yara_unescape(out@) == drop_cr(t.take(i)),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            proof! { assert(t.take(i) =~= t); }
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            lemma_escape_char(c);
            lemma_body_concat(out@, escape_char(c));
            reveal_with_fuel(drop_cr, 2);
            assert(seq![c].drop_last() =~= Seq::<char>::empty());
            assert(t.take(i + 1).last() == c);
            if c == '\r' {
                assert(drop_cr(seq![c]) =~= seq![]);
            } else {
                assert(drop_cr(seq![c]) =~= seq![c]);
            }
        }
        proof_decl! { let ghost before = out@; }
        push_escaped(&mut out, c);
        proof! {
            assert(out@ == before + escape_char(c));
            i = i + 1;
        };
    }
    proof! { assert(t.take(i) =~= t); }
    out
}

/// Writes `c` as the inside of a YARA string literal has it ([`escape_string`]).
#[verus_spec(ensures final(out)@ == old(out)@ + escape_char(c))]
fn push_escaped(out: &mut String, c: char) {
    if c == '\\' {
        out.push('\\');
        out.push('\\');
    } else if c == '"' {
        out.push('\\');
        out.push('"');
    } else if c == '\n' {
        out.push('\\');
        out.push('n');
    } else if c == '\t' {
        out.push('\\');
        out.push('t');
    } else if c == '\r' {
    } else if c.is_ascii_control() {
        let v = c as u32;
        out.push('\\');
        out.push('x');
        #[expect(
            clippy::cast_possible_truncation,
            reason = "an ASCII control character is below 128"
        )]
        let high = (v / 16) as u8;
        let low = (v % 16) as u8;
        out.push(hex_digit_exec(high));
        out.push(hex_digit_exec(low));
    } else {
        out.push(c);
    }
    proof! { assert(out@ =~= old(out)@ + escape_char(c)); }
}

/// A run of [`escape_string`]'s output, and the bytes of the text it writes.
#[verus_verify]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    /// Where its bytes start in the text.
    pub from: usize,
    /// Where they end.
    pub to: usize,
    /// The escape that stands for the one character there; `None` when the
    /// text is copied as it is.
    pub escape: Option<String>,
}

/// [`escape_string`]'s output run by run, for a caller that keeps where each
/// byte comes from: the text copied as it is, and each escape as a run of its
/// own. No run is empty, so a dropped `\r` has none.
///
/// Proved (#4732): the runs, one after the other, are `escape_string(text)`
/// (`runs_bytes`), and each of its bytes comes from the byte `places` says
/// (`runs_places`): a copied byte from itself, a byte of an escape from the
/// first byte of the character it stands for. `lemma_places` says what that
/// gives a map: one place for each byte written, inside the text and in order.
#[must_use]
#[verus_spec(runs =>
    ensures
        runs_bytes(encode_utf8(text@), runs@) == encode_utf8(escaped(text@)),
        runs_places(runs@) == places(text@),
        forall|k: int| 0 <= k < runs@.len() ==> run_wf(text@, #[trigger] runs@[k]),
)]
#[expect(
    clippy::while_let_loop,
    reason = "Verus has no `while let`: the loop carries its invariants"
)]
pub fn escape_runs(text: &str) -> Vec<Run> {
    proof_decl! { let ghost t = text@; }
    proof_decl! { let ghost b = encode_utf8(t); }
    #[expect(
        clippy::needless_as_bytes,
        reason = "`text.len()` has no exact spec in vstd, the slice's does"
    )]
    let len = text.as_bytes().len();
    let mut runs: Vec<Run> = Vec::new();
    let mut chars = text.chars();
    let mut from: usize = 0;
    let mut at: usize = 0;
    // The chars read, and those written: `t[g..i]` waits to be copied.
    proof_decl! { let ghost mut i: int = 0; }
    proof_decl! { let ghost mut g: int = 0; }
    proof! {
        assert(text.spec_bytes() == b);
        lemma_encode_utf8_len(t);
        assert(t.take(0) =~= Seq::<char>::empty());
        assert(encode_utf8(Seq::<char>::empty()) =~= seq![]);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            t == text@,
            b == encode_utf8(t),
            len == b.len(),
            len == utf8_len(t),
            0 <= g <= i <= t.len(),
            chars.remaining() == t.skip(i),
            at == utf8_len(t.take(i)),
            from == utf8_len(t.take(g)),
            forall|k: int| g <= k < i ==> !is_escaped(#[trigger] t[k]),
            runs_bytes(b, runs@) == encode_utf8(escaped(t.take(g))),
            runs_places(runs@) == places(t.take(g)),
            forall|k: int| 0 <= k < runs@.len() ==> run_wf(t, #[trigger] runs@[k]),
        ensures
            i == t.len(),
        decreases t.len() - i,
    ))]
    loop {
        let Some(c) = chars.next() else {
            break;
        };
        proof! {
            assert(c == t[i]);
            assert(t.take(i + 1).drop_last() =~= t.take(i));
            lemma_prefix_monotonic(t, i + 1, t.len() as int);
            assert(t.take(t.len() as int) =~= t);
        }
        let next = at + char_len_utf8(c);
        if c == '\\' || c == '"' || c.is_ascii_control() {
            proof_decl! { let ghost held = runs@; }
            push_copied(&mut runs, from, at);
            proof! {
                lemma_copied(t, g, i);
                lemma_flush(t, g, i, held, runs@);
                lemma_step(t, i);
                g = i + 1;
            }
            proof! {
                if c == '\r' {
                    assert(encode_utf8(escape_char(c)) =~= seq![]);
                    assert(runs_bytes(b, runs@) =~= encode_utf8(escaped(t.take(i + 1))));
                    assert(runs_places(runs@) =~= places(t.take(i + 1)));
                }
            }
            // A dropped `\r` is no text at all.
            if c != '\r' {
                let mut escape = String::new();
                push_escaped(&mut escape, c);
                let run = Run {
                    from: at,
                    to: next,
                    escape: Some(escape),
                };
                proof_decl! { let ghost before = runs@; }
                runs.push(run);
                proof! {
                    assert(run.escape->0@ =~= escape_char(c));
                    lemma_escape_bytes(c);
                    lemma_prefix_boundary(t, i);
                    lemma_prefix_boundary(t, i + 1);
                    lemma_push_run(b, before, run);
                    assert(run_places(run) =~= char_places(at as int, c));
                }
            }
            from = next;
        }
        at = next;
        proof! { i = i + 1; }
    }
    proof_decl! { let ghost held = runs@; }
    push_copied(&mut runs, from, len);
    proof! {
        assert(t.take(i) =~= t);
        lemma_copied(t, g, i);
        lemma_flush(t, g, i, held, runs@);
    }
    runs
}

/// The text from `from` to `to`, copied, unless it is empty.
#[verus_spec(
    ensures
        from < to ==> final(runs)@ == old(runs)@.push(Run { from, to, escape: None }),
        from >= to ==> final(runs)@ == old(runs)@,
)]
fn push_copied(runs: &mut Vec<Run>, from: usize, to: usize) {
    if from < to {
        runs.push(Run {
            from,
            to,
            escape: None,
        });
    }
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// Whether `c` is a hex digit YARA reads in `\xNN`, and its value.
pub open spec fn hex_value(c: char) -> Option<u8> {
    if '0' <= c && c <= '9' {
        Some(((c as u32) - 48) as u8)
    } else if 'a' <= c && c <= 'f' {
        Some(((c as u32) - 87) as u8)
    } else if 'A' <= c && c <= 'F' {
        Some(((c as u32) - 55) as u8)
    } else {
        None
    }
}

/// How [`escape_string`] writes one character.
pub open spec fn escape_char(c: char) -> Seq<char> {
    if c == '\\' {
        seq!['\\', '\\']
    } else if c == '"' {
        seq!['\\', '"']
    } else if c == '\n' {
        seq!['\\', 'n']
    } else if c == '\t' {
        seq!['\\', 't']
    } else if c == '\r' {
        seq![]
    } else if is_ascii_control(c) {
        seq!['\\', 'x', hex_digit(((c as u32) / 16) as u8), hex_digit(((c as u32) % 16) as u8)]
    } else {
        seq![c]
    }
}

/// `t` escaped: each character written by [`escape_char`], in order.
pub open spec fn escaped(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else {
        escaped(t.drop_last()) + escape_char(t.last())
    }
}

/// `t` without its `\r`.
pub open spec fn drop_cr(t: Seq<char>) -> Seq<char>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else if t.last() == '\r' {
        drop_cr(t.drop_last())
    } else {
        drop_cr(t.drop_last()).push(t.last())
    }
}

/// Whether `s` is the inside of a YARA string literal that YARA reads to its
/// end, and only to its end, with the `"` that follows it: a run of plain
/// characters (never `"`, `\` or an ASCII control character) and the escapes
/// `\\`, `\"`, `\n`, `\t` and `\xNN`. No character of the text can close the
/// literal early or start another token (#1939).
pub open spec fn yara_body(s: Seq<char>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == '\\' {
        s.len() >= 2 && if s[1] == '\\' || s[1] == '"' || s[1] == 'n' || s[1] == 't' {
            yara_body(s.skip(2))
        } else {
            s[1] == 'x' && s.len() >= 4 && hex_value(s[2]) is Some && hex_value(s[3]) is Some
                && yara_body(s.skip(4))
        }
    } else {
        s[0] != '"' && !is_ascii_control(s[0]) && yara_body(s.skip(1))
    }
}

/// The text YARA reads from a string literal's inside `s`: each escape read
/// as the character it stands for, every other character as itself.
pub open spec fn yara_unescape(s: Seq<char>) -> Seq<char>
    decreases s.len(),
{
    if s.len() == 0 {
        seq![]
    } else if s[0] == '\\' && s.len() >= 2 && (s[1] == '\\' || s[1] == '"') {
        seq![s[1]] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 2 && s[1] == 'n' {
        seq!['\n'] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 2 && s[1] == 't' {
        seq!['\t'] + yara_unescape(s.skip(2))
    } else if s[0] == '\\' && s.len() >= 4 && s[1] == 'x' && hex_value(s[2]) is Some && hex_value(
        s[3],
    ) is Some {
        seq![((hex_value(s[2])->0 * 16 + hex_value(s[3])->0) as u8) as char] + yara_unescape(
            s.skip(4),
        )
    } else {
        seq![s[0]] + yara_unescape(s.skip(1))
    }
}

/// A body followed by a body is a body, and YARA reads the two in turn.
proof fn lemma_body_concat(a: Seq<char>, b: Seq<char>)
    requires
        yara_body(a),
        yara_body(b),
    ensures
        yara_body(a + b),
        yara_unescape(a + b) == yara_unescape(a) + yara_unescape(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(yara_unescape(a) =~= seq![]);
        assert(seq![] + yara_unescape(b) =~= yara_unescape(b));
    } else {
        let n: int = if a[0] != '\\' {
            1
        } else if a[1] == 'x' {
            4
        } else {
            2
        };
        assert((a + b).skip(n) =~= a.skip(n) + b);
        assert((a + b)[0] == a[0]);
        if n >= 2 {
            assert((a + b)[1] == a[1]);
        }
        if n == 4 {
            assert((a + b)[2] == a[2] && (a + b)[3] == a[3]);
        }
        lemma_body_concat(a.skip(n), b);
        let head = yara_unescape(a).take(1);
        assert(yara_unescape(a) =~= head + yara_unescape(a.skip(n)));
        assert(yara_unescape(a + b) =~= head + yara_unescape(a.skip(n) + b));
        assert(head + (yara_unescape(a.skip(n)) + yara_unescape(b)) =~= (head + yara_unescape(
            a.skip(n),
        )) + yara_unescape(b));
    }
}

/// Whether [`escape_string`] writes `c` as something else than itself.
pub open spec fn is_escaped(c: char) -> bool {
    c == '\\' || c == '"' || is_ascii_control(c)
}

/// The bytes run `r` writes, of a text whose bytes are `b`.
pub open spec fn run_bytes(b: Seq<u8>, r: Run) -> Seq<u8> {
    match r.escape {
        Some(e) => encode_utf8(e@),
        None => b.subrange(r.from as int, r.to as int),
    }
}

/// The byte of the text each byte of run `r` comes from.
pub open spec fn run_places(r: Run) -> Seq<int> {
    match r.escape {
        Some(e) => Seq::new(encode_utf8(e@).len(), |k: int| r.from as int),
        None => Seq::new((r.to - r.from) as nat, |k: int| r.from + k),
    }
}

/// The bytes the runs write, one after the other.
pub open spec fn runs_bytes(b: Seq<u8>, runs: Seq<Run>) -> Seq<u8>
    decreases runs.len(),
{
    if runs.len() == 0 {
        seq![]
    } else {
        runs_bytes(b, runs.drop_last()) + run_bytes(b, runs.last())
    }
}

/// The byte of the text each byte the runs write comes from.
pub open spec fn runs_places(runs: Seq<Run>) -> Seq<int>
    decreases runs.len(),
{
    if runs.len() == 0 {
        seq![]
    } else {
        runs_places(runs.drop_last()) + run_places(runs.last())
    }
}

/// Run `r` of text `t` is not empty, starts and ends on characters of `t`,
/// and, when it is an escape, is that of the one character there.
pub open spec fn run_wf(t: Seq<char>, r: Run) -> bool {
    &&& r.from < r.to <= utf8_len(t)
    &&& char_boundary(t, r.from as nat)
    &&& char_boundary(t, r.to as nat)
    &&& r.escape matches Some(e) ==> {
        let c = t[chars_within(t, r.from as nat) as int];
        is_escaped(c) && c != '\r' && e@ == escape_char(c) && r.to == r.from + char_utf8_len(c)
    }
}

/// The byte each byte written for `c` comes from, `c` starting at byte `at`:
/// `at` for an escape, and its own byte for a character that stays.
pub open spec fn char_places(at: int, c: char) -> Seq<int> {
    if is_escaped(c) {
        Seq::new(escape_char(c).len(), |k: int| at)
    } else {
        Seq::new(char_utf8_len(c), |k: int| at + k)
    }
}

/// The byte of `t` each byte of `escaped(t)` comes from.
pub open spec fn places(t: Seq<char>) -> Seq<int>
    decreases t.len(),
{
    if t.len() == 0 {
        seq![]
    } else {
        places(t.drop_last()) + char_places(utf8_len(t.drop_last()) as int, t.last())
    }
}

/// Each byte of `escaped(t)` has a place, inside `t`, and a later byte never
/// comes from before an earlier one. So the places looked up in a map of `t`
/// make a map of the escaped text, ordered when `t`'s is.
pub proof fn lemma_places(t: Seq<char>)
    ensures
        places(t).len() == encode_utf8(escaped(t)).len(),
        forall|k: int| 0 <= k < places(t).len() ==> 0 <= #[trigger] places(t)[k] < utf8_len(t),
        forall|j: int, k: int|
            0 <= j <= k < places(t).len() ==> #[trigger] places(t)[j] <= #[trigger] places(t)[k],
    decreases t.len(),
{
    if t.len() == 0 {
        assert(encode_utf8(escaped(t)) =~= seq![]);
    } else {
        let head = t.drop_last();
        let c = t.last();
        lemma_places(head);
        lemma_char_lengths(c);
        encode_utf8_concat(escaped(head), escape_char(c));
        lemma_escape_bytes(c);
        let own = char_places(utf8_len(head) as int, c);
        assert forall|k: int| 0 <= k < places(t).len() implies 0 <= #[trigger] places(t)[k]
            < utf8_len(t) by {
            if k < places(head).len() {
                assert(places(t)[k] == places(head)[k]);
            } else {
                assert(places(t)[k] == own[k - places(head).len()]);
            }
        }
        assert forall|j: int, k: int| 0 <= j <= k < places(t).len() implies #[trigger] places(t)[j]
            <= #[trigger] places(t)[k] by {
            let n = places(head).len();
            if k < n {
                assert(places(t)[j] == places(head)[j] && places(t)[k] == places(head)[k]);
            } else if j < n {
                assert(places(t)[j] == places(head)[j] && places(t)[k] == own[k - n]);
            } else {
                assert(places(t)[j] == own[j - n] && places(t)[k] == own[k - n]);
            }
        }
    }
}

/// The map of the escaped text: each byte's place looked up in `map`, the
/// map of `t` (one entry for each byte).
pub open spec fn escaped_map(t: Seq<char>, map: Seq<usize>) -> Seq<usize> {
    places(t).map_values(|p: int| map[p])
}

/// The map of the escaped text is as long as it, takes every entry from
/// `t`'s map, and is in order when that one is.
pub proof fn lemma_escaped_map(t: Seq<char>, map: Seq<usize>)
    requires
        map.len() == utf8_len(t),
    ensures
        escaped_map(t, map).len() == encode_utf8(escaped(t)).len(),
        forall|k: int|
            0 <= k < escaped_map(t, map).len() ==> map.contains(#[trigger] escaped_map(t, map)[k]),
        (forall|i: int, j: int| 0 <= i <= j < map.len() ==> map[i] <= map[j]) ==> forall|
            j: int,
            k: int,
        |
            0 <= j <= k < escaped_map(t, map).len() ==> #[trigger] escaped_map(t, map)[j]
                <= #[trigger] escaped_map(t, map)[k],
{
    lemma_places(t);
    assert forall|k: int| 0 <= k < escaped_map(t, map).len() implies map.contains(
        #[trigger] escaped_map(t, map)[k],
    ) by {
        assert(map[places(t)[k]] == escaped_map(t, map)[k]);
    }
}

/// What is written for one character has a byte for each place, and is empty
/// for a `\r` alone.
proof fn lemma_escape_bytes(c: char)
    ensures
        encode_utf8(escape_char(c)).len() == char_places(0, c).len(),
        is_escaped(c) ==> encode_utf8(escape_char(c)).len() == escape_char(c).len(),
        is_escaped(c) && c != '\r' ==> escape_char(c).len() > 0,
{
    let e = escape_char(c);
    lemma_encode_utf8_len(e);
    if is_escaped(c) {
        if c != '\\' && c != '"' && c != '\n' && c != '\t' && c != '\r' {
            lemma_hex_digits(c as u32);
        }
        assert(forall|k: int| 0 <= k < e.len() ==> (#[trigger] e[k] as u32) < 0x80);
        lemma_ascii_lengths(e);
    } else {
        assert(e =~= seq![c]);
        reveal_with_fuel(utf8_len, 2);
        assert(e.drop_last() =~= seq![]);
    }
}

/// One more character: its escape follows the text escaped so far.
proof fn lemma_step(t: Seq<char>, i: int)
    requires
        0 <= i < t.len(),
    ensures
        escaped(t.take(i + 1)) == escaped(t.take(i)) + escape_char(t[i]),
        encode_utf8(escaped(t.take(i + 1))) == encode_utf8(escaped(t.take(i))) + encode_utf8(
            escape_char(t[i]),
        ),
        places(t.take(i + 1)) == places(t.take(i)) + char_places(
            utf8_len(t.take(i)) as int,
            t[i],
        ),
        utf8_len(t.take(i + 1)) == utf8_len(t.take(i)) + char_utf8_len(t[i]),
{
    assert(t.take(i + 1).drop_last() =~= t.take(i));
    assert(t.take(i + 1).last() == t[i]);
    encode_utf8_concat(escaped(t.take(i)), escape_char(t[i]));
}

/// Characters `g` to `i`, none of them escaped, are written as their bytes
/// are, each from itself.
proof fn lemma_copied(t: Seq<char>, g: int, i: int)
    requires
        0 <= g <= i <= t.len(),
        forall|k: int| g <= k < i ==> !is_escaped(#[trigger] t[k]),
    ensures
        g < i ==> utf8_len(t.take(g)) < utf8_len(t.take(i)),
        g == i ==> utf8_len(t.take(g)) == utf8_len(t.take(i)),
        utf8_len(t.take(i)) <= encode_utf8(t).len(),
        encode_utf8(escaped(t.take(i))) == encode_utf8(escaped(t.take(g))) + encode_utf8(
            t,
        ).subrange(utf8_len(t.take(g)) as int, utf8_len(t.take(i)) as int),
        places(t.take(i)) == places(t.take(g)) + Seq::new(
            (utf8_len(t.take(i)) - utf8_len(t.take(g))) as nat,
            |k: int| utf8_len(t.take(g)) + k,
        ),
        char_boundary(t, utf8_len(t.take(g))),
        char_boundary(t, utf8_len(t.take(i))),
    decreases i - g,
{
    let b = encode_utf8(t);
    let from = utf8_len(t.take(g)) as int;
    lemma_prefix_boundary(t, g);
    lemma_prefix_boundary(t, i);
    lemma_prefix_monotonic(t, i, t.len() as int);
    assert(t.take(t.len() as int) =~= t);
    lemma_encode_utf8_len(t);
    if g == i {
        assert(b.subrange(from, from) =~= seq![]);
        assert(encode_utf8(escaped(t.take(g))) + Seq::<u8>::empty() =~= encode_utf8(
            escaped(t.take(g)),
        ));
        assert(places(t.take(i)) =~= places(t.take(g)) + Seq::new(0nat, |k: int| from + k));
    } else {
        let mid = utf8_len(t.take(i - 1)) as int;
        let end = utf8_len(t.take(i)) as int;
        let c = t[i - 1];
        lemma_copied(t, g, i - 1);
        lemma_step(t, i - 1);
        lemma_prefix_strict(t, g, i);
        lemma_encode_utf8_take(t, i - 1);
        lemma_encode_utf8_take(t, i);
        assert(!is_escaped(c));
        assert(escape_char(c) =~= seq![c]);
        assert(t.take(i) =~= t.take(i - 1) + seq![c]);
        encode_utf8_concat(t.take(i - 1), seq![c]);
        assert(encode_utf8(seq![c]) =~= b.subrange(mid, end));
        assert(b.subrange(from, mid) + b.subrange(mid, end) =~= b.subrange(from, end));
        assert(encode_utf8(escaped(t.take(i))) =~= encode_utf8(escaped(t.take(g))) + b.subrange(
            from,
            end,
        ));
        assert(places(t.take(i)) =~= places(t.take(g)) + Seq::new(
            (end - from) as nat,
            |k: int| from + k,
        ));
    }
}

/// A run more writes its bytes after the others'.
proof fn lemma_push_run(b: Seq<u8>, runs: Seq<Run>, r: Run)
    ensures
        runs_bytes(b, runs.push(r)) == runs_bytes(b, runs) + run_bytes(b, r),
        runs_places(runs.push(r)) == runs_places(runs) + run_places(r),
{
    assert(runs.push(r).drop_last() =~= runs);
}

/// After the characters waiting to be copied are pushed as one run, the runs
/// write everything up to character `i`.
proof fn lemma_flush(t: Seq<char>, g: int, i: int, held: Seq<Run>, runs: Seq<Run>)
    requires
        0 <= g <= i <= t.len(),
        forall|k: int| g <= k < i ==> !is_escaped(#[trigger] t[k]),
        utf8_len(t) <= usize::MAX,
        runs_bytes(encode_utf8(t), held) == encode_utf8(escaped(t.take(g))),
        runs_places(held) == places(t.take(g)),
        forall|k: int| 0 <= k < held.len() ==> run_wf(t, #[trigger] held[k]),
        g == i ==> runs == held,
        g < i ==> runs == held.push(
            Run {
                from: utf8_len(t.take(g)) as usize,
                to: utf8_len(t.take(i)) as usize,
                escape: None,
            },
        ),
    ensures
        runs_bytes(encode_utf8(t), runs) == encode_utf8(escaped(t.take(i))),
        runs_places(runs) == places(t.take(i)),
        forall|k: int| 0 <= k < runs.len() ==> run_wf(t, #[trigger] runs[k]),
{
    lemma_copied(t, g, i);
    lemma_encode_utf8_len(t);
    if g < i {
        let from = utf8_len(t.take(g));
        let r = Run {
            from: from as usize,
            to: utf8_len(t.take(i)) as usize,
            escape: None,
        };
        lemma_push_run(encode_utf8(t), held, r);
        assert(run_places(r) =~= Seq::new((r.to - r.from) as nat, |k: int| from + k));
        assert(run_wf(t, r));
    }
}

/// The digits of a byte: two hex digits YARA reads back as the byte.
proof fn lemma_hex_digits(v: u32)
    requires
        v < 256,
    ensures
        hex_value(hex_digit((v / 16) as u8)) == Some((v / 16) as u8),
        hex_value(hex_digit((v % 16) as u8)) == Some((v % 16) as u8),
        (((v / 16) as u8) * 16 + ((v % 16) as u8)) as u8 == v as u8,
{
}

/// One character's escape is a body that YARA reads as the character, or as
/// nothing for a `\r`.
proof fn lemma_escape_char(c: char)
    ensures
        yara_body(escape_char(c)),
        yara_unescape(escape_char(c)) == drop_cr(seq![c]),
{
    reveal_with_fuel(yara_body, 3);
    reveal_with_fuel(yara_unescape, 3);
    reveal_with_fuel(drop_cr, 2);
    let e = escape_char(c);
    assert(seq![c].drop_last() =~= Seq::<char>::empty());
    assert(drop_cr(Seq::<char>::empty()) =~= seq![]);
    if c == '\r' {
        assert(e =~= seq![]);
    } else if c == '\\' || c == '"' || c == '\n' || c == '\t' {
        assert(e.skip(2) =~= seq![]);
        assert(yara_unescape(e) =~= seq![c]);
    } else if is_ascii_control(c) {
        let v = c as u32;
        lemma_hex_digits(v);
        assert(e.skip(4) =~= seq![]);
        assert(hex_value(e[2]) is Some && hex_value(e[3]) is Some);
        assert(yara_body(e));
        assert(((v as u8) as char) == c);
        assert(yara_unescape(e) =~= seq![c]);
    } else {
        assert(e.skip(1) =~= seq![]);
        assert(yara_unescape(e) =~= seq![c]);
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_quotes_backslashes_and_control_characters() {
        assert_eq!(escape_string("a\"b\\c\nd\r"), "a\\\"b\\\\c\\nd");
        assert_eq!(escape_string("a\tb"), "a\\tb");
        assert_eq!(escape_string("\0\u{1}\u{1b}\u{7f}"), "\\x00\\x01\\x1b\\x7f");
        assert_eq!(escape_string("crlf\r\nline"), "crlf\\nline");
        assert_eq!(escape_string("é 😀 \u{85}"), "é 😀 \u{85}");
    }

    fn run(from: usize, to: usize, escape: Option<&str>) -> Run {
        Run {
            from,
            to,
            escape: escape.map(str::to_owned),
        }
    }

    #[test]
    fn a_run_for_each_escape_and_each_text_between() {
        assert_eq!(
            escape_runs("é\"b\r\n\u{1}😀"),
            [
                run(0, 2, None),
                run(2, 3, Some("\\\"")),
                run(3, 4, None),
                run(5, 6, Some("\\n")),
                run(6, 7, Some("\\x01")),
                run(7, 11, None),
            ]
        );
        assert_eq!(escape_runs("plain"), [run(0, 5, None)]);
        assert_eq!(escape_runs("\\"), [run(0, 1, Some("\\\\"))]);
        assert_eq!(escape_runs("\r"), []);
        assert_eq!(escape_runs(""), []);
    }

    #[test]
    fn the_runs_are_the_escaped_text() {
        for text in ["", "a\r\nb", "\"é\\\"", "\t\u{7f}\u{80}x", "\r\r"] {
            let written: String = escape_runs(text)
                .into_iter()
                .map(|run| {
                    run.escape
                        .unwrap_or_else(|| text.get(run.from..run.to).unwrap().to_owned())
                })
                .collect();
            assert_eq!(written, escape_string(text));
        }
    }
}
