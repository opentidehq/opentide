//! Verus: proved in #4121
//!
//! The strict reader: a pattern read as RE2 reads it (what Sigma's `re` modifier needs), and
//! handed to `regex` normalised. See the parent module for what is shared.
//!
//! - every literal is written as `\x{HEX}` (or as itself when alphanumeric), so no character of
//!   the source can mean anything else to `regex` (`[`, `&&` and `--` in a class, `\<`, `#`);
//! - a brace that is not a repetition is a literal, `\Q…\E` is its literals, an octal escape is
//!   its code point, `\C` is any character, a named group is a plain group (RE2 lets two
//!   groups share a name), and a `\p{…}` is one of RE2's: a general category, `Any` or a script;
//! - what RE2 refuses is refused here ([`Fault`]): a repetition after a repetition (`a**`,
//!   `a*+`, `a{2}{3}`), without an operand, over 1,000 (alone or nested: `(a{500}){3}`), a
//!   back-reference or any `\` + letter RE2 lacks, `(?=`, `(?<!` and the other look-arounds, a
//!   flag outside `imsU`, an unclosed group or class, a descending range.
//!
//! One pass over the pattern's characters, the groups on a stack of the reader's own (never the
//! call stack): any nesting depth is the heap's.

use super::{
    MAX_REPEAT, find_char, find_posix_end, is_posix_class, octal_digits, octal_value, push_chars,
    push_hex,
};
#[cfg(verus_keep_ghost)]
use super::{
    concat, done, find_from, lemma_piece, lemma_rewrites_empty, no_posix_end_from, posix_from,
    renders, rewrites, rewritten_by,
};
use vstd::prelude::*;

/// Why RE2 refuses a pattern, as [`read`] finds it, with the spans (character offsets into the
/// pattern) of the text RE2's message quotes.
#[verus_verify]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fault {
    /// `)` with no group open.
    UnexpectedClose,
    /// A group never closed: the message quotes the pattern from here.
    MissingClose(usize),
    /// `(?=`, `(?!`, `(?<=`, `(?<!`: the two characters after `(?` that the message shows.
    LookAround(usize, usize),
    /// A named group whose name or `>` is wrong: the group's text.
    NamedGroup(usize, usize),
    /// A flag group with a flag RE2 lacks: the group's text so far.
    PerlOperator(usize, usize),
    /// A repetition of a repetition: from the first operator to the end of the second.
    BadRepetition(usize, usize),
    /// A repetition operator with nothing to repeat.
    NoArgument(usize, usize),
    /// A count over 1,000, alone or nested, or a range `{3,2}`.
    RepetitionSize(usize, usize),
    /// A backslash ends the pattern.
    TrailingBackslash,
    /// `\` and a letter or digit RE2 has no escape for.
    BadEscape(char),
    /// A `\x` escape that is not one: its text.
    BadEscapeSpan(usize, usize),
    /// A class escape where a character of a range is needed.
    BadEscapeBare,
    /// `\p` or `\P` with a name RE2 does not have: its text.
    BadProperty(usize, usize),
    /// A class never closed: the message quotes the pattern from here.
    MissingBracket(usize),
    /// `[[:name:]]` with a name RE2 does not have: the name's span.
    BadClassName(usize, usize),
    /// A range whose end is before its start.
    BadRange(char, char),
}

/// What an escape is: a character, or already written (a class, a property, an assertion).
#[verus_verify]
#[derive(Clone, Copy)]
enum Esc {
    Char(char),
    Written,
}

/// One group being read (the pattern itself is the first): what its next repetition may repeat.
#[verus_verify]
#[derive(Clone, Copy)]
struct Frame {
    /// Whether something stands to be repeated: not at the start of the group or after `|`.
    operand: bool,
    /// Whether the repetition operator that came last is still the last token.
    repeated: bool,
    /// Where that operator starts.
    from: usize,
    /// The nested counted repetitions' product on the last thing read.
    last: u32,
    /// The largest such product in the group.
    widest: u32,
}

#[verus_verify]
impl Frame {
    #[verus_spec(r =>
        ensures
            frame_ok(r),
            r == frame0(),
    )]
    fn new() -> Frame {
        Frame {
            operand: false,
            repeated: false,
            from: 0,
            last: 1,
            widest: 1,
        }
    }
}

/// The character `c` as `scalar` the pattern's code point: a surrogate, which RE2 reads and
/// `regex` has no character for, is U+FFFD.
#[verus_spec(r =>
    ensures
        (code < 0xD800 || (0xDFFF < code && code <= 0x10FFFF)) ==> r as u32 == code,
)]
fn scalar(code: u32) -> char {
    char::from_u32(code).unwrap_or('\u{FFFD}')
}

/// Whether `c` is a character of a group's name (`char::is_alphanumeric` or `_`).
#[verus_verify]
fn is_name_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Whether `chars[from..to]` is one of RE2's general categories (`L`, `Lu`, `Nd`, …): a name of
/// one or more ASCII letters, as the table has them.
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r ==> from < to <= chars@.len() && all_names(chars@.subrange(from as int, to as int)),
)]
fn is_category(chars: &[char], from: usize, to: usize) -> bool {
    const CATEGORIES: &[&str] = &[
        "C", "Cc", "Cf", "Co", "Cs", "L", "Ll", "Lm", "Lo", "Lt", "Lu", "M", "Mc", "Me", "Mn", "N",
        "Nd", "Nl", "No", "P", "Pc", "Pd", "Pe", "Pf", "Pi", "Po", "Ps", "S", "Sc", "Sk", "Sm",
        "So", "Z", "Zl", "Zp", "Zs",
    ];
    chars.get(from..to).is_some_and(|name| {
        CATEGORIES
            .iter()
            .any(|c| c.chars().eq(name.iter().copied()))
    })
}

/// Writes `v`'s decimal digits.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + dec_digits(v as nat),
    decreases v,
)]
fn push_dec(out: &mut String, v: u32) {
    if v >= 10 {
        push_dec(out, v / 10);
    }
    proof_decl! { let ghost mid = out@; }
    out.push((48 + (v % 10) as u8) as char);
    proof! {
        assert(out@ =~= mid + seq![digit_char((v % 10) as nat)]);
        if v >= 10 {
            assert(dec_digits(v as nat) == dec_digits((v / 10) as nat).push(
                digit_char((v % 10) as nat),
            ));
        }
        assert(out@ =~= old(out)@ + dec_digits(v as nat));
    }
}

/// The literal `c` as the normalised pattern writes it: an ASCII letter or digit as itself,
/// anything else as `\x{HEX}`.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + lit_code(c as u32 as nat),
)]
fn push_lit(out: &mut String, c: char) {
    if c.is_ascii_alphanumeric() {
        out.push(c);
        proof! {
            assert(is_alnum(c));
            assert(out@ =~= old(out)@ + lit_code(c as u32 as nat));
        }
    } else {
        proof! { assert(!is_alnum(c)); }
        push_hex(out, true, c as u32);
    }
}

/// Writes the set-aside flag groups, which wait for the token after the repetitions they may
/// have in front of them.
#[verus_spec(
    requires
        i <= chars@.len(),
        done(None, chars@, i as int, old(out)@),
        flag_text(old(pending)@),
        old(pending)@.len() == 0 || i > 0,
    ensures
        done(None, chars@, i as int, final(out)@),
        final(pending)@.len() == 0,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the contract reads chars, i")
)]
fn flush(chars: &[char], i: usize, pending: &mut Vec<char>, out: &mut String) {
    let mut k = 0;
    proof_decl! { let ghost post = pending@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= pending@.len(),
            pending@ == post,
            out@ == old(out)@ + post.take(k as int),
        decreases pending@.len() - k,
    ))]
    while k < pending.len() {
        out.push(pending[k]);
        k += 1;
        proof! { assert(out@ =~= old(out)@ + post.take(k as int)) by {
            assert(post.take(k as int).drop_last() =~= post.take(k as int - 1));
        } }
    }
    proof! {
        assert(post.take(k as int) =~= post);
        lemma_flush(chars@, i as int, old(out)@, post);
    }
    pending.clear();
}

/// Something that can be repeated has been read.
#[verus_spec(
    requires
        frame_ok(*old(cur)),
    ensures
        frame_ok(*final(cur)),
        old(cur).widest == final(cur).widest,
        *final(cur) == atomed(*old(cur)),
)]
fn atom(cur: &mut Frame) {
    cur.operand = true;
    cur.repeated = false;
    cur.last = 1;
}

/// The raw character at `i` (one of syntax: `raw_char`), written as it is.
#[verus_spec(
    requires
        i < chars@.len(),
        raw_char(chars@[i as int]),
        done(None, chars@, i as int, old(out)@),
    ensures
        done(None, chars@, i as int + 1, final(out)@),
)]
fn push_raw(chars: &[char], i: usize, out: &mut String) {
    proof_decl! { let ghost before = out@; }
    out.push(chars[i]);
    proof! {
        let piece = chars@.subrange(i as int, i + 1);
        assert(out@ =~= before + piece);
        assert(piece.len() == 1 && piece[0] == chars@[i as int]);
        assert(renders_strict(piece, piece));
        lemma_piece(None, chars@, i as int, i + 1, before, piece);
    }
}

/// The literal `c`, which the piece `chars[i..j]` stands for (the character itself, or an
/// escape that names it), written.
#[verus_spec(
    requires
        i < j <= chars@.len(),
        done(None, chars@, i as int, old(out)@),
        (j == i + 1 && chars@[i as int] == c)
            || lit_escape(chars@.subrange(i as int, j as int), c as u32 as nat),
    ensures
        done(None, chars@, j as int, final(out)@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        unused_variables,
        reason = "ghost: only the contract reads chars, i, j"
    )
)]
fn push_lit_piece(chars: &[char], i: usize, j: usize, c: char, out: &mut String) {
    proof_decl! { let ghost before = out@; }
    push_lit(out, c);
    proof! {
        if j == i + 1 && chars@[i as int] == c {
            assert(chars@.subrange(i as int, j as int) =~= seq![c]);
        }
        lemma_piece(None, chars@, i as int, j as int, before, lit_code(c as u32 as nat));
    }
}

/// The literal character `c` at `i`.
#[verus_spec(
    requires
        i < chars@.len(),
        chars@[i as int] == c,
        done(None, chars@, i as int, old(out)@),
    ensures
        done(None, chars@, i as int + 1, final(out)@),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "ghost: only the contract reads chars, i")
)]
fn push_lit_at(chars: &[char], i: usize, c: char, out: &mut String) {
    proof_decl! { let ghost before = out@; }
    push_lit(out, c);
    proof! {
        assert(chars@.subrange(i as int, i + 1) =~= seq![c]);
        lemma_piece(None, chars@, i as int, i + 1, before, lit_code(c as u32 as nat));
    }
}

/// RE2's `ParseInteger`: the digits at `from` (no leading zero before another digit, and not
/// past nine of them), their value and where they end.
#[verus_spec(r =>
    requires
        from <= chars@.len(),
    ensures
        r matches Some(found) ==> from < found.1 <= chars@.len() && found.0 < 1_000_000_000
            && all_digits(chars@.subrange(from as int, found.1 as int))
            && integer_at(chars@, from as int) == Some((found.0 as nat, found.1 as int)),
        r is None ==> integer_at(chars@, from as int) is None,
)]
fn integer(chars: &[char], from: usize) -> Option<(u32, usize)> {
    let len = chars.len();
    let mut at = from;
    let mut v: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= len == chars@.len(),
            v < 1_000_000_000,
            all_digits(chars@.subrange(from as int, at as int)),
            v as nat == num(chars@, from as int, at as int),
            digits_end(chars@, from as int) == digits_end(chars@, at as int),
        decreases len - at,
    ))]
    while at < len && chars[at].is_ascii_digit() {
        if v < 100_000_000 {
            v = v * 10 + (chars[at] as u32 - '0' as u32);
        }
        proof! {
            assert(is_digit(chars@[at as int]));
            assert(num(chars@, from as int, at as int + 1) == (if num(chars@, from as int, at as int)
                < 100_000_000 {
                num(chars@, from as int, at as int) * 10 + ((chars@[at as int] as int - 48) as nat)
            } else {
                num(chars@, from as int, at as int)
            }));
            assert(digits_end(chars@, at as int) == digits_end(chars@, at as int + 1));
            let was = chars@.subrange(from as int, at as int);
            let now = chars@.subrange(from as int, at as int + 1);
            assert forall|k: int| 0 <= k < now.len() implies is_digit(#[trigger] now[k]) by {
                if k < was.len() {
                    assert(now[k] == was[k]);
                } else {
                    assert(now[k] == chars@[at as int]);
                }
            }
        }
        at += 1;
    }
    let digits = at - from;
    if digits == 0 || digits > 9 || (digits > 1 && chars[from] == '0') {
        return None;
    }
    Some((v, at))
}

/// The bounds of a repetition whose digits start at `from` (after the `{`), and where it ends,
/// when it is one: RE2's `MaybeParseRepeat`.
#[verus_spec(r =>
    requires
        1 <= from <= chars@.len(),
        chars@[from as int - 1] == '{',
    ensures
        r matches Some(found) ==> from + 2 <= found.2 <= chars@.len() && found.0 < 1_000_000_000
            && (found.1 matches Some(h) ==> h < 1_000_000_000) && chars@[found.2 - 1] == '}'
            && count_core(chars@.subrange(from as int - 1, found.2 as int))
            && bounds_at(chars@, from as int) == Some((
                found.0 as nat,
                opt_nat(found.1),
                found.2 as int,
            )),
        r is None ==> bounds_at(chars@, from as int) is None,
)]
fn bounds(chars: &[char], from: usize) -> Option<(u32, Option<u32>, usize)> {
    let len = chars.len();
    let (low, at) = integer(chars, from)?;
    proof_decl! { let ghost lo = chars@.subrange(from as int, at as int); }
    if at < len && chars[at] == '}' {
        proof! {
            let s = chars@.subrange(from as int - 1, at as int + 1);
            assert(s =~= count_shape(lo, Seq::empty(), false));
            assert(count_core(s));
        }
        return Some((low, Some(low), at + 1));
    }
    if at < len && chars[at] == ',' {
        let after = at + 1;
        if after < len && chars[after] == '}' {
            proof! {
                let s = chars@.subrange(from as int - 1, after as int + 1);
                assert(s =~= count_shape(lo, Seq::empty(), true));
                assert(count_core(s));
            }
            return Some((low, None, after + 1));
        }
        let (high, next) = integer(chars, after)?;
        if next < len && chars[next] == '}' {
            proof! {
                let hi = chars@.subrange(after as int, next as int);
                let s = chars@.subrange(from as int - 1, next as int + 1);
                assert(s =~= count_shape(lo, hi, true));
                assert(count_core(s));
            }
            return Some((low, Some(high), next + 1));
        }
    }
    None
}

/// The repeated thing's nested product with a count of `times`, when it stays within RE2's
/// bound: the product, unless `times` is 0 (which repeats nothing and keeps `last`).
#[verus_spec(r =>
    requires
        last <= MAX_REPEAT,
        times <= MAX_REPEAT,
    ensures
        r is Some <==> (times == 0 || last * times <= MAX_REPEAT),
        r matches Some(p) ==> p as int == (if times > 0 { last * times } else { last as int }),
)]
fn product(last: u32, times: u32) -> Option<u32> {
    if times == 0 {
        return Some(last);
    }
    proof! {
        assert(last * times <= 1_000_000) by (nonlinear_arith)
            requires last <= 1000, times <= 1000;
    }
    let p = last * times;
    if p > MAX_REPEAT {
        return None;
    }
    Some(p)
}

/// The control escape's code point (`\n` is a line feed), and the flag of whether there is one.
#[verus_spec(r =>
    ensures
        r.0 == ctrl_escape_char(c),
        r.0 ==> r.1 as u32 as nat == control_code(c),
)]
fn control(c: char) -> (bool, char) {
    match c {
        'a' => (true, '\u{7}'),
        'f' => (true, '\u{c}'),
        'n' => (true, '\n'),
        'r' => (true, '\r'),
        't' => (true, '\t'),
        'v' => (true, '\u{b}'),
        _ => (false, ' '),
    }
}

/// The value of a hexadecimal digit.
#[verus_spec(r =>
    ensures
        opt_nat(r) == hex_digit_of(c),
)]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not `RangeInclusive::contains`"
)]
fn hex_value(c: char) -> Option<u32> {
    if '0' <= c && c <= '9' {
        Some(c as u32 - '0' as u32)
    } else if 'a' <= c && c <= 'f' {
        Some(c as u32 - 'a' as u32 + 10)
    } else if 'A' <= c && c <= 'F' {
        Some(c as u32 - 'A' as u32 + 10)
    } else {
        None
    }
}

/// The index after `at`, or the end `len` when `at` is not before it.
#[verus_spec(r =>
    ensures
        r as int == if at < len { at as int + 1 } else { len as int },
)]
fn next_or_end(at: usize, len: usize) -> usize {
    if at < len { at + 1 } else { len }
}

/// After `\x` (the backslash is at `i`): two hexadecimal digits, or any number in braces up to
/// U+10FFFF. The index after it, and the character, or the text of an escape that is not one.
#[verus_spec(r =>
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '\\',
        chars@[i + 1] == 'x',
    ensures
        r matches Ok(found) ==> i + 4 <= found.0 <= chars@.len() && found.0 as int == (
            if i + 2 < chars@.len() && chars@[i + 2] == '{' {
                find_from(chars@, i as int + 3, '}') + 1
            } else {
                i as int + 4
            }),
        r matches Err(f) ==> f is BadEscapeSpan,
)]
fn hex_escape(chars: &[char], i: usize) -> Result<(usize, char), Fault> {
    let len = chars.len();
    let mut at = i + 2;
    let mut code: u32 = 0;
    if at < len && chars[at] == '{' {
        at += 1;
        let mut digits = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i + 3 <= at <= len == chars@.len(),
                code <= 0x10_FFFF,
                digits + i + 3 == at,
                find_from(chars@, i as int + 3, '}') == find_from(chars@, at as int, '}'),
            decreases len - at,
        ))]
        while at < len {
            let Some(d) = hex_value(chars[at]) else {
                break;
            };
            code = code * 16 + d;
            if code > 0x10_FFFF {
                return Err(Fault::BadEscapeSpan(i, next_or_end(at, len)));
            }
            digits += 1;
            proof! {
                assert(find_from(chars@, at as int, '}') == find_from(chars@, at as int + 1, '}'));
            }
            at += 1;
        }
        if digits == 0 || at >= len || chars[at] != '}' {
            return Err(Fault::BadEscapeSpan(i, next_or_end(at, len)));
        }
        at += 1;
    } else {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= 2,
                at == i + 2 + k,
                at <= len == chars@.len(),
                (k == 0 && code == 0) || (k == 1 && code < 16) || (k == 2 && code < 256),
            decreases 2 - k,
        ))]
        while k < 2 {
            if at >= len {
                return Err(Fault::BadEscapeSpan(i, next_or_end(at, len)));
            }
            let Some(d) = hex_value(chars[at]) else {
                return Err(Fault::BadEscapeSpan(i, next_or_end(at, len)));
            };
            code = code * 16 + d;
            at += 1;
            k += 1;
        }
    }
    Ok((at, scalar(code)))
}

/// Whether `chars[from..to]` is a script's name by shape: words of one capital and lower-case
/// letters, joined by `_` (and `SignWriting`), as RE2 spells them.
#[verus_spec(r =>
    requires
        from <= to <= chars@.len(),
    ensures
        r ==> from < to && all_names(chars@.subrange(from as int, to as int)),
)]
fn shaped(chars: &[char], from: usize, to: usize) -> bool {
    if to - from == 11
        && chars[from] == 'S'
        && chars[from + 1] == 'i'
        && chars[from + 2] == 'g'
        && chars[from + 3] == 'n'
        && chars[from + 4] == 'W'
        && chars[from + 5] == 'r'
        && chars[from + 6] == 'i'
        && chars[from + 7] == 't'
        && chars[from + 8] == 'i'
        && chars[from + 9] == 'n'
        && chars[from + 10] == 'g'
    {
        proof! {
            assert forall|k: int| 0 <= k < 11 implies name_char(
                #[trigger] chars@.subrange(from as int, to as int)[k],
            ) by {
                assert(chars@.subrange(from as int, to as int)[k] == chars@[from as int + k]);
            }
        }
        return true;
    }
    // At the start of a word: the next letter is a capital.
    let mut start = true;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to <= chars@.len(),
            !start ==> from < at,
            forall|k: int| from <= k < at ==> name_char(#[trigger] chars@[k]),
        decreases to - at,
    ))]
    while at < to {
        let c = chars[at];
        if c == '_' {
            if start {
                return false;
            }
            start = true;
        } else if start {
            if !c.is_ascii_uppercase() {
                return false;
            }
            start = false;
        } else if !c.is_ascii_lowercase() {
            return false;
        }
        at += 1;
    }
    proof! {
        if !start {
            assert forall|k: int| 0 <= k < chars@.subrange(from as int, to as int).len() implies name_char(
                #[trigger] chars@.subrange(from as int, to as int)[k],
            ) by {
                assert(chars@.subrange(from as int, to as int)[k] == chars@[from as int + k]);
            }
        }
    }
    !start
}

/// Whether `chars[from..to]` is one of RE2's: `Any`, a general category or a script.
#[verus_spec(r =>
    requires
        from <= to <= chars@.len(),
    ensures
        r ==> from < to && all_names(chars@.subrange(from as int, to as int)),
)]
pub(super) fn known_property<S: Scripts>(
    chars: &[char],
    from: usize,
    to: usize,
    scripts: &mut S,
) -> bool {
    if to - from == 3 && chars[from] == 'A' && chars[from + 1] == 'n' && chars[from + 2] == 'y' {
        proof! {
            assert forall|k: int| 0 <= k < 3 implies name_char(
                #[trigger] chars@.subrange(from as int, to as int)[k],
            ) by {
                assert(chars@.subrange(from as int, to as int)[k] == chars@[from as int + k]);
            }
        }
        return true;
    }
    if is_category(chars, from, to) {
        return true;
    }
    // A script: a name of a script's shape (a cheap gate) that the host knows as one
    // (`Re2Scripts`: RE2's own list, exact).
    shaped(chars, from, to) && scripts.known(chars, from, to)
}

/// After `\p` or `\P` (the backslash at `i`): `\pL`, `\p{Greek}`, `\p{^Lu}`: RE2's categories,
/// `Any` and scripts, written as `regex` writes them. The index after it.
#[verus_spec(r =>
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '\\',
        chars@[i + 1] == 'p' || chars@[i + 1] == 'P',
        done(None, chars@, i as int, old(out)@),
    ensures
        r matches Ok(j) ==> i + 2 < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && j as int == (if i + 2 < chars@.len() && chars@[i + 2] == '{' {
                find_from(chars@, i as int + 3, '}') + 1
            } else {
                i as int + 3
            }),
        r matches Err(f) ==> f is BadProperty,
)]
fn property<S: Scripts>(
    chars: &[char],
    i: usize,
    scripts: &mut S,
    out: &mut String,
) -> Result<usize, Fault> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    let negated = chars[i + 1] == 'P';
    let mut at = i + 2;
    if at >= len {
        return Err(Fault::BadProperty(i, len));
    }
    let mut from = at;
    let to;
    let braced = chars[at] == '{';
    if braced {
        let Some(close) = find_char(chars, at + 1, '}') else {
            return Err(Fault::BadProperty(i, len));
        };
        from = at + 1;
        to = close;
        at = close + 1;
    } else {
        to = at + 1;
        at += 1;
    }
    let mut negated = negated;
    proof_decl! { let ghost base = from; }
    if from < to && chars[from] == '^' {
        negated = !negated;
        from += 1;
    }
    if !known_property(chars, from, to, scripts) {
        return Err(Fault::BadProperty(i, at));
    }
    let pc = if negated { 'P' } else { 'p' };
    out.push('\\');
    out.push(pc);
    out.push('{');
    push_chars(out, chars, from, to);
    out.push('}');
    proof! {
        let piece = chars@.subrange(i as int, at as int);
        let name = chars@.subrange(from as int, to as int);
        assert(piece[0] == chars@[i as int] && piece[1] == chars@[i as int + 1]);
        assert(from == base || (from == base + 1 && chars@[base as int] == '^'));
        if braced {
            assert(piece[2] == chars@[i as int + 2]);
            assert(piece.last() == chars@[at as int - 1]);
            assert(piece.len() >= 4);
            if from == base {
                assert(name =~= piece.subrange(3, piece.len() - 1));
            } else {
                assert(piece[3] == chars@[i as int + 3]);
                assert(piece.len() >= 5);
                assert(name =~= piece.subrange(4, piece.len() - 1));
            }
        } else {
            assert(piece.len() == 3);
            assert(from == base);
            assert(name =~= seq![piece[2]]);
        }
        assert(prop_name(piece, name));
        assert(prop_out(pc, name) == seq!['\\', pc, '{'] + name + seq!['}']);
        let o = prop_out(pc, name);
        assert(out@ =~= before + o);
        assert(prop_piece(piece, o));
        lemma_piece(None, chars@, i as int, at as int, before, o);
    }
    Ok(at)
}

/// The escape that starts with the `\` at `i`: the index after it and what it is. A class, a
/// property, an assertion and `\C` are written here, and a character is left to the caller.
///
/// Which escapes it refuses, and how, is `escape_fault`'s: exactly those, but for a `\x` or `\p`
/// (whose own faults these are).
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '\\',
        done(None, chars@, i as int, old(out)@),
    ensures
        r matches Ok(found) ==> i + 2 <= found.0 <= chars@.len() && (match found.1 {
            Esc::Char(c) => final(out)@ == old(out)@ && lit_escape(
                chars@.subrange(i as int, found.0 as int),
                c as u32 as nat,
            ),
            Esc::Written => done(None, chars@, found.0 as int, final(out)@),
        }) && found.0 as int == esc_end(chars@, i as int)
            && (in_class ==> ((found.1 is Written) == esc_written(chars@, i as int))),
        spelled_out(chars@, i as int) ==> (r matches Err(f) ==> f is BadEscapeSpan
            || f is BadProperty),
        !spelled_out(chars@, i as int) ==> (match escape_fault(chars@, i as int, in_class) {
            Some(f) => r == Err::<(usize, Esc), Fault>(f),
            None => r is Ok,
        }),
)]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus reads comparisons, not `RangeInclusive::contains`"
)]
fn escape<S: Scripts>(
    chars: &[char],
    i: usize,
    in_class: bool,
    scripts: &mut S,
    out: &mut String,
) -> Result<(usize, Esc), Fault> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    if i + 1 >= len {
        return Err(Fault::TrailingBackslash);
    }
    let c = chars[i + 1];
    if '0' <= c && c <= '7' {
        // `\1` to `\7` alone is a back-reference; with an octal digit after it an octal
        // escape, and `\0` always one: up to three digits.
        let count = octal_digits(chars, i);
        proof! { assert(count as int == oct_n(chars@, i as int)); }
        if c != '0' && count < 2 {
            return Err(Fault::BadEscape(c));
        }
        let code = octal_value(chars, i, count);
        let ch = scalar(code);
        proof! {
            let piece = chars@.subrange(i as int, i as int + 1 + count as int);
            assert(piece.drop_first() =~= chars@.subrange(i as int + 1, i as int + 1 + count as int));
            assert(piece[0] == '\\');
            assert forall|k: int| 1 <= k < piece.len() implies is_octal(#[trigger] piece[k]) by {
                assert(piece[k] == chars@[i as int + k]);
            }
            assert(is_octal_escape(piece));
        }
        return Ok((i + 1 + count, Esc::Char(ch)));
    }
    if c == 'x' {
        let (at, ch) = hex_escape(chars, i)?;
        proof! { assert(lit_escape(chars@.subrange(i as int, at as int), ch as u32 as nat)); }
        return Ok((at, Esc::Char(ch)));
    }
    let (is_control, ch) = control(c);
    if is_control {
        proof! {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece[0] == '\\' && piece[1] == c);
            assert(lit_escape(piece, ch as u32 as nat));
        }
        return Ok((i + 2, Esc::Char(ch)));
    }
    if c == 'd' || c == 'D' || c == 's' || c == 'S' || c == 'w' || c == 'W' {
        out.push('\\');
        out.push(c);
        proof! {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece[0] == '\\' && piece[1] == c);
            assert(out@ =~= before + seq!['\\', c]);
            assert(class_escape(piece) && piece =~= seq!['\\', c]);
            lemma_piece(None, chars@, i as int, i as int + 2, before, seq!['\\', c]);
        }
        return Ok((i + 2, Esc::Written));
    }
    if c == 'p' || c == 'P' {
        let at = property(chars, i, scripts, out)?;
        return Ok((at, Esc::Written));
    }
    if !in_class && (c == 'A' || c == 'z' || c == 'b' || c == 'B') {
        out.push('\\');
        out.push(c);
        proof! {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece[0] == '\\' && piece[1] == c);
            assert(out@ =~= before + seq!['\\', c]);
            assert(class_escape(piece) && piece =~= seq!['\\', c]);
            lemma_piece(None, chars@, i as int, i as int + 2, before, seq!['\\', c]);
        }
        return Ok((i + 2, Esc::Written));
    }
    if !in_class && c == 'C' {
        // RE2: any one byte; here, any one character.
        out.push('(');
        out.push('?');
        out.push('s');
        out.push(':');
        out.push('.');
        out.push(')');
        proof! {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece[0] == '\\' && piece[1] == c);
            let o = seq!['(', '?', 's', ':', '.', ')'];
            assert(piece =~= seq!['\\', 'C']);
            assert(out@ =~= before + o);
            lemma_piece(None, chars@, i as int, i as int + 2, before, o);
        }
        return Ok((i + 2, Esc::Written));
    }
    // Any other ASCII character that is no letter or digit stands for itself.
    if c.is_ascii() && !c.is_ascii_alphanumeric() {
        proof! {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece[0] == '\\' && piece[1] == c);
            assert(lit_escape(piece, c as u32 as nat));
        }
        return Ok((i + 2, Esc::Char(c)));
    }
    Err(Fault::BadEscape(c))
}

/// Appends the flag character `c`.
#[verus_spec(
    requires
        flag_char(c),
        flag_text(old(v)@),
    ensures
        flag_text(final(v)@),
        final(v)@ == old(v)@.push(c),
)]
fn push_flag(v: &mut Vec<char>, c: char) {
    proof_decl! { let ghost was = v@; }
    v.push(c);
    proof! {
        assert forall|m: int| 0 <= m < v@.len() implies flag_char(#[trigger] v@[m]) by {
            if m < was.len() {
                assert(v@[m] == was[m]);
            }
        }
    }
}

/// Writes `v`'s elements.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + v@,
)]
fn push_all(out: &mut String, v: &[char]) {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= v@.len(),
            out@ == old(out)@ + v@.take(k as int),
        decreases v@.len() - k,
    ))]
    while k < v.len() {
        out.push(v[k]);
        k += 1;
        proof! {
            assert(out@ =~= old(out)@ + v@.take(k as int)) by {
                assert(v@.take(k as int).drop_last() =~= v@.take(k as int - 1));
            }
        }
    }
    proof! { assert(v@.take(k as int) =~= v@); }
}

/// Appends `from` to the flag groups set aside.
#[verus_spec(
    requires
        flag_text(old(pending)@),
        flag_text(from@),
    ensures
        flag_text(final(pending)@),
)]
fn set_aside(pending: &mut Vec<char>, from: &[char]) {
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= from@.len(),
            flag_text(pending@),
            flag_text(from@),
        decreases from@.len() - k,
    ))]
    while k < from.len() {
        proof_decl! { let ghost was = pending@; }
        pending.push(from[k]);
        proof! {
            assert forall|m: int| 0 <= m < pending@.len() implies flag_char(#[trigger] pending@[m]) by {
                if m < was.len() {
                    assert(pending@[m] == was[m]);
                } else {
                    assert(pending@[m] == from@[k as int]);
                }
            }
        }
        k += 1;
    }
}

/// Opens a group: what was read before it can no longer be repeated by what follows the group.
#[verus_spec(
    requires
        frame_ok(*old(cur)),
        stack_ok(old(stack)@),
    ensures
        frame_ok(*final(cur)),
        stack_ok(final(stack)@),
        *final(cur) == frame0(),
        final(stack)@ == old(stack)@.push(opened(*old(cur))),
)]
fn push_frame(cur: &mut Frame, stack: &mut Vec<Frame>) {
    cur.repeated = false;
    proof_decl! { let ghost was = stack@; }
    stack.push(*cur);
    proof! {
        assert forall|k: int| 0 <= k < stack@.len() implies frame_ok(#[trigger] stack@[k]) by {
            if k < was.len() {
                assert(stack@[k] == was[k]);
            }
        }
    }
    *cur = Frame::new();
}

/// A repetition: `*`, `+`, `?` (and a lazy `?` after them) at `i`. The index after it.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        rep_op_char(chars@[i as int]),
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
    ensures
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && rep_step(chars@, i as int, *old(cur)) == (j as int, *final(cur)),
        frame_ok(*final(cur)),
)]
fn repeat(chars: &[char], i: usize, cur: &mut Frame, out: &mut String) -> Result<usize, Fault> {
    let len = chars.len();
    proof_decl! { let ghost before = out@; }
    let op = chars[i];
    let mut at = i + 1;
    let lazy = at < len && chars[at] == '?';
    if lazy {
        at += 1;
    }
    if cur.repeated {
        return Err(Fault::BadRepetition(cur.from, at));
    }
    if !cur.operand {
        return Err(Fault::NoArgument(i, at));
    }
    out.push(op);
    if lazy {
        out.push('?');
    }
    cur.repeated = true;
    cur.from = i;
    proof! {
        if lazy {
            let piece = chars@.subrange(i as int, i as int + 2);
            assert(piece =~= seq![op, '?']);
            assert(out@ =~= before + seq![op, '?']);
            assert(piece[0] == chars@[i as int] && piece[1] == chars@[i as int + 1]);
            assert(renders_strict(piece, seq![op, '?']));
            lemma_piece(None, chars@, i as int, i as int + 2, before, seq![op, '?']);
        } else {
            let piece = chars@.subrange(i as int, i as int + 1);
            assert(out@ =~= before + piece);
            assert(piece[0] == chars@[i as int]);
            assert(renders_strict(piece, piece));
            lemma_piece(None, chars@, i as int, i as int + 1, before, piece);
        }
    }
    Ok(at)
}

/// Writes `{low}`, `{low,}` or `{low,high}`, and a lazy `?`.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + count_out(low as nat, opt_nat(high), lazy),
)]
fn put_count(out: &mut String, low: u32, high: Option<u32>, lazy: bool) {
    out.push('{');
    push_dec(out, low);
    if let Some(h) = high {
        if h != low {
            out.push(',');
            push_dec(out, h);
        }
    } else {
        out.push(',');
    }
    out.push('}');
    if lazy {
        out.push('?');
    }
    proof! {
        assert(out@ =~= old(out)@ + count_out(low as nat, opt_nat(high), lazy));
    }
}

/// The `{` at `i`: a repetition `{n}`, `{n,}` or `{n,m}` of the group's last item, or a
/// literal. The index after it, or the fault `counted_fault` names: it refuses exactly those.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '{',
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
        flag_text(old(pending)@),
        old(pending)@.len() == 0 || i > 0,
    ensures
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && counted_step(chars@, i as int, *old(cur)) == (j as int, *final(cur), false),
        match counted_fault(chars@, i as int, *old(cur)) {
            Some(f) => r == Err::<usize, Fault>(f),
            None => r is Ok,
        },
        frame_ok(*final(cur)),
        flag_text(final(pending)@),
)]
fn counted(
    chars: &[char],
    i: usize,
    cur: &mut Frame,
    pending: &mut Vec<char>,
    out: &mut String,
) -> Result<usize, Fault> {
    let len = chars.len();
    let Some((low, high, end)) = bounds(chars, i + 1) else {
        flush(chars, i, pending, out);
        push_lit_at(chars, i, '{', out);
        atom(cur);
        return Ok(i + 1);
    };
    let mut at = end;
    let lazy = at < len && chars[at] == '?';
    if lazy {
        at += 1;
    }
    if cur.repeated {
        return Err(Fault::BadRepetition(cur.from, at));
    }
    let too_high = match high {
        Some(h) => h > MAX_REPEAT || h < low,
        None => false,
    };
    if low > MAX_REPEAT || too_high {
        return Err(Fault::RepetitionSize(i, at));
    }
    if !cur.operand {
        return Err(Fault::NoArgument(i, at));
    }
    // What the thing repeated nests: the product of the counts around it, at most 1,000.
    let times = match high {
        Some(h) => h,
        None => low,
    };
    let Some(p) = product(cur.last, times) else {
        return Err(Fault::RepetitionSize(i, at));
    };
    cur.last = p;
    if p > cur.widest {
        cur.widest = p;
    }
    cur.repeated = true;
    cur.from = i;
    proof_decl! { let ghost before = out@; }
    put_count(out, low, high, lazy);
    proof! {
        let piece = chars@.subrange(i as int, at as int);
        let core = chars@.subrange(i as int, end as int);
        let o = count_out(low as nat, opt_nat(high), lazy);
        assert(count_core(core));
        if lazy {
            assert(piece.drop_last() =~= core);
            assert(piece.last() == chars@[end as int]);
        } else {
            assert(piece =~= core);
        }
        assert(count_text(piece));
        lemma_count_out(low as nat, opt_nat(high), lazy);
        assert(renders_strict(piece, o));
        assert(out@ =~= before + o);
        lemma_piece(None, chars@, i as int, at as int, before, o);
    }
    Ok(at)
}

/// The group opened at `i` by a `(` that `?` follows, and is no look-around or name: flags
/// `(?i)` (set aside, until the token that is no repetition), or `(?i-s:` (a group). The index
/// after it.
#[verus_spec(r =>
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '(',
        chars@[i + 1] == '?',
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
        stack_ok(old(stack)@),
        flag_text(old(pending)@),
        old(pending)@.len() == 0 || i > 0,
    ensures
        r matches Ok(j) ==> i + 2 < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && flag_end(chars@, i as int + 2) + 1 == j && (chars@[j - 1] == ':' || chars@[j - 1]
            == ')') && (chars@[j - 1] == ':' ==> (*final(cur) == frame0() && final(stack)@
            == old(stack)@.push(opened(*old(cur)))))
            && (chars@[j - 1] == ')' ==> (*final(cur) == Frame { repeated: false, ..*old(cur) }
            && final(stack)@ == old(stack)@)),
        frame_ok(*final(cur)),
        stack_ok(final(stack)@),
        flag_text(final(pending)@),
)]
#[expect(
    clippy::too_many_lines,
    reason = "one branch per kind of flag group, as RE2 reads them"
)]
fn flag_group(
    chars: &[char],
    i: usize,
    cur: &mut Frame,
    stack: &mut Vec<Frame>,
    pending: &mut Vec<char>,
    out: &mut String,
) -> Result<usize, Fault> {
    let len = chars.len();
    let mut on: Vec<char> = Vec::new();
    let mut off: Vec<char> = Vec::new();
    let mut at = i + 2;
    let mut negated = false;
    let mut saw = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 2 <= at <= len == chars@.len(),
            chars@[i as int] == '(',
            chars@[i + 1] == '?',
            flag_text(on@),
            flag_text(off@),
            frame_ok(*cur),
            stack_ok(stack@),
            *cur == *old(cur),
            stack@ == old(stack)@,
            flag_text(pending@),
            pending@.len() == 0 || i > 0,
            done(None, chars@, i as int, out@),
            chars@.subrange(i as int + 2, at as int) == on@ + (if negated {
                seq!['-'] + off@
            } else {
                Seq::empty()
            }),
            !negated ==> off@.len() == 0,
            negated ==> (saw <==> off@.len() > 0),
            forall|k: int|
                i + 2 <= k < at ==> flag_letter(#[trigger] chars@[k]) || chars@[k] == '-',
        decreases len - at,
    ))]
    while at < len {
        let c = chars[at];
        at += 1;
        proof_decl! {
            let ghost before_on = on@;
            let ghost before_off = off@;
            let ghost sub = chars@.subrange(i as int + 2, at as int - 1);
        }
        proof! {
            assert(chars@.subrange(i as int + 2, at as int) =~= sub.push(c));
        }
        if c == 'i' || c == 'm' || c == 's' || c == 'U' {
            saw = true;
            if negated {
                push_flag(&mut off, c);
                proof! {
                    assert(seq!['-'] + off@ =~= (seq!['-'] + before_off).push(c));
                    assert(on@ + (seq!['-'] + off@) =~= (on@ + (seq!['-'] + before_off)).push(c));
                }
            } else {
                push_flag(&mut on, c);
                proof! {
                    assert(on@ =~= before_on.push(c));
                }
            }
        } else if c == '-' && !negated {
            negated = true;
            saw = false;
            proof! {
                assert(sub =~= on@);
                assert(on@ + (seq!['-'] + off@) =~= on@.push('-'));
            }
        } else if c == ':' || c == ')' {
            proof! {
                assert forall|k: int| i + 2 <= k < at - 1 implies chars@[k] != ':' && chars@[k]
                    != ')' by {
                    assert(flag_letter(chars@[k]) || chars@[k] == '-');
                }
                lemma_flag_end(chars@, i as int + 2, at as int - 1);
            }
            if negated && !saw {
                return Err(Fault::PerlOperator(i, at));
            }
            let flags_empty = on.is_empty() && off.is_empty();
            if c == ':' {
                flush(chars, i, pending, out);
                proof_decl! { let ghost before = out@; }
                out.push('(');
                out.push('?');
                push_all(out, &on);
                if !off.is_empty() {
                    out.push('-');
                    push_all(out, &off);
                }
                out.push(':');
                push_frame(cur, stack);
                proof! {
                    let piece = chars@.subrange(i as int, at as int);
                    let dash = if off@.len() > 0 { seq!['-'] + off@ } else { Seq::empty() };
                    let o = seq!['(', '?'] + on@ + dash + seq![':'];
                    lemma_flag_piece(chars@, i as int, at as int - 1, on@, off@, negated);
                    assert(flag_open(piece));
                    assert(piece =~= o);
                    assert(renders_strict(piece, o));
                    assert(out@ =~= before + o);
                    lemma_piece(None, chars@, i as int, at as int, before, o);
                }
                return Ok(at);
            }
            if !flags_empty {
                let mut group: Vec<char> = Vec::new();
                push_flag(&mut group, '(');
                push_flag(&mut group, '?');
                let mut k = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        k <= on@.len(),
                        flag_text(group@),
                        flag_text(on@),
                    decreases on@.len() - k,
                ))]
                while k < on.len() {
                    proof! { assert(flag_char(on@[k as int])); }
                    push_flag(&mut group, on[k]);
                    k += 1;
                }
                if !off.is_empty() {
                    push_flag(&mut group, '-');
                    let mut k = 0;
                    #[cfg_attr(verus_keep_ghost, verus_spec(
                        invariant
                            k <= off@.len(),
                            flag_text(group@),
                            flag_text(off@),
                        decreases off@.len() - k,
                    ))]
                    while k < off.len() {
                        proof! { assert(flag_char(off@[k as int])); }
                        push_flag(&mut group, off[k]);
                        k += 1;
                    }
                }
                push_flag(&mut group, ')');
                set_aside(pending, &group);
            }
            cur.repeated = false;
            proof! {
                let piece = chars@.subrange(i as int, at as int);
                lemma_flag_piece(chars@, i as int, at as int - 1, on@, off@, negated);
                assert(flag_set(piece));
                assert(renders_strict(piece, Seq::empty()));
                assert(out@ =~= out@ + Seq::<char>::empty());
                lemma_piece(None, chars@, i as int, at as int, out@, Seq::empty());
            }
            return Ok(at);
        } else {
            return Err(Fault::PerlOperator(i, at));
        }
    }
    Err(Fault::MissingClose(i))
}

/// The `(` at `i`: a group, a named group (written as a plain one) or flags. The index after
/// what it read.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '(',
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
        stack_ok(old(stack)@),
        flag_text(old(pending)@),
        old(pending)@.len() == 0 || i > 0,
    ensures
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && open_step(chars@, i as int, *old(cur), old(stack)@) == (Step {
                j: j as int,
                cur: *final(cur),
                stack: final(stack)@,
                big: false,
                stray: false,
            }),
        frame_ok(*final(cur)),
        stack_ok(final(stack)@),
        flag_text(final(pending)@),
)]
fn open(
    chars: &[char],
    i: usize,
    cur: &mut Frame,
    stack: &mut Vec<Frame>,
    pending: &mut Vec<char>,
    out: &mut String,
) -> Result<usize, Fault> {
    let len = chars.len();
    if i + 1 >= len || chars[i + 1] != '?' {
        flush(chars, i, pending, out);
        push_raw(chars, i, out);
        push_frame(cur, stack);
        return Ok(i + 1);
    }
    let has2 = len - i > 2;
    let a = if has2 { chars[i + 2] } else { ' ' };
    let has3 = len - i > 3;
    let b = if has3 { chars[i + 3] } else { ' ' };
    // Look-arounds: RE2 has none.
    if has2 && (a == '=' || a == '!' || (a == '<' && has3 && (b == '=' || b == '!'))) {
        return Err(Fault::LookAround(
            i + 2,
            if len - i >= 4 { i + 4 } else { len },
        ));
    }
    // A named group, `(?P<name>…)` or `(?<name>…)`: an ordinary group here.
    let from = if has2 && a == 'P' && has3 && b == '<' {
        i + 4
    } else if has2 && a == '<' {
        i + 3
    } else {
        return flag_group(chars, i, cur, stack, pending, out);
    };
    let Some(close) = find_char(chars, from, '>') else {
        return Err(Fault::NamedGroup(i, len));
    };
    let mut k = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= k <= close < len == chars@.len(),
            i < from,
            chars@[i as int] == '(',
            chars@[i + 1] == '?',
            frame_ok(*cur),
            stack_ok(stack@),
            done(None, chars@, i as int, out@),
            flag_text(pending@),
            pending@.len() == 0 || i > 0,
        decreases close - k,
    ))]
    while k < close {
        if !is_name_char(chars[k]) {
            return Err(Fault::NamedGroup(i, close + 1));
        }
        k += 1;
    }
    if from == close {
        return Err(Fault::NamedGroup(i, close + 1));
    }
    flush(chars, i, pending, out);
    proof_decl! { let ghost before = out@; }
    out.push('(');
    push_frame(cur, stack);
    proof! {
        let piece = chars@.subrange(i as int, close as int + 1);
        assert(piece[0] == chars@[i as int] && piece[1] == chars@[i as int + 1]);
        assert(piece.last() == chars@[close as int]);
        assert(piece[2] == chars@[i as int + 2]);
        if piece[2] != '<' {
            assert(piece[3] == chars@[i as int + 3]);
        }
        assert(named_open(piece)) by {
            assert forall|k: int| name_from(piece) <= k < piece.len() - 1 implies #[trigger] piece[k]
                != '>' by {
                assert(piece[k] == chars@[i as int + k]);
            }
        }
        assert(renders_strict(piece, seq!['(']));
        assert(out@ =~= before + seq!['(']);
        lemma_piece(None, chars@, i as int, close as int + 1, before, seq!['(']);
    }
    Ok(close + 1)
}

/// The class that the `[` at `i` opens: items are literals, ranges, `\d`-style classes and
/// `[:alpha:]`. The index after its `]`. `gone` is set once no `:]` is left in the pattern past
/// the cursor.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '[',
        done(None, chars@, i as int, old(out)@),
        *old(gone) ==> no_posix_end_from(chars@, i as int + 2),
    ensures
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@)
            && (*final(gone) ==> no_posix_end_from(chars@, j as int + 2))
            && j as int == class_end(chars@, i as int),
)]
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "one branch per item of a class, as RE2 reads them; `i`, `j`, `q`, `c` are offsets and the character"
)]
fn class<S: Scripts>(
    chars: &[char],
    i: usize,
    scripts: &mut S,
    gone: &mut bool,
    out: &mut String,
) -> Result<usize, Fault> {
    let len = chars.len();
    proof_decl! { let ghost b0 = out@; }
    out.push('[');
    proof! {
        assert(out@ =~= b0 + chars@.subrange(i as int, i as int + 1));
        lemma_piece(None, chars@, i as int, i as int + 1, b0, chars@.subrange(i as int, i as int + 1));
    }
    let mut at = i + 1;
    if at < len && chars[at] == '^' {
        push_raw(chars, at, out);
        at += 1;
    }
    let mut first = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < at <= len == chars@.len(),
            done(None, chars@, at as int, out@),
            *gone ==> no_posix_end_from(chars@, at as int + 2),
            class_scan(chars@, at as int, first) == class_end(chars@, i as int),
        decreases len - at,
    ))]
    while at < len {
        let q = at;
        let c = chars[q];
        at += 1;
        proof_decl! { let ghost first0 = first; }
        if c == ']' && !first {
            push_raw(chars, q, out);
            proof! {
                assert(class_scan(chars@, q as int, first0) == q as int + 1);
                assert(at as int == class_end(chars@, i as int));
            }
            return Ok(at);
        }
        first = false;
        if c == '[' && at < len && chars[at] == ':' {
            // A POSIX class `[:alpha:]`.
            let found = if *gone {
                proof! { lemma_no_posix(chars@, at as int + 1); }
                None
            } else {
                find_posix_end(chars, at + 1)
            };
            proof! {
                assert(found is Some ==> posix_from(chars@, at as int + 1) == found->Some_0 as int);
                assert(found is None ==> posix_from(chars@, at as int + 1) == len as int);
            }
            if let Some(end) = found {
                // An empty name (`[[::]]`) has the `:` of its `:]` here, never a `^`.
                let from = if chars[at + 1] == '^' { at + 2 } else { at + 1 };
                if !is_posix_class(chars, from, end) {
                    return Err(Fault::BadClassName(at + 1, end));
                }
                proof_decl! { let ghost before = out@; }
                push_chars(out, chars, q, end + 2);
                proof! {
                    let piece = chars@.subrange(q as int, end as int + 2);
                    assert(piece[0] == chars@[q as int] && piece[1] == chars@[q as int + 1]);
                    assert(piece.last() == chars@[end as int + 1]);
                    assert(piece[piece.len() - 2] == chars@[end as int]);
                    assert(posix_piece(piece)) by {
                        assert forall|k: int| 2 <= k < piece.len() - 2 implies ('a' <= #[trigger] piece[k]
                            <= 'z') || (k == 2 && piece[k] == '^') by {
                            assert(piece[k] == chars@[q as int + k]);
                        }
                    }
                    assert(renders_strict(piece, piece));
                    lemma_piece(None, chars@, q as int, end as int + 2, before, piece);
                }
                at = end + 2;
                proof! {
                    assert(class_scan(chars@, q as int, first0) == class_scan(chars@, at as int, false));
                }
                continue;
            }
            *gone = true;
        }
        // A character, an escape or the start of a range.
        let low;
        if c == '\\' {
            match escape(chars, q, true, scripts, out)? {
                (j, Esc::Char(ch)) => {
                    low = ch;
                    at = j;
                }
                (j, Esc::Written) => {
                    at = j;
                    proof! {
                        assert(class_scan(chars@, q as int, first0) == class_scan(chars@, at as int, false));
                    }
                    continue;
                }
            }
        } else {
            low = c;
        }
        // A range, unless the dash is the last thing in the class.
        if len - at > 1 && chars[at] == '-' && chars[at + 1] != ']' {
            let dash = at;
            push_lit_piece(chars, q, dash, low, out);
            push_raw(chars, dash, out);
            let hs = dash + 1;
            let h = chars[hs];
            at = hs + 1;
            let high;
            if h == '\\' {
                match escape(chars, hs, true, scripts, out)? {
                    (j, Esc::Char(ch)) => {
                        high = ch;
                        at = j;
                    }
                    (_, Esc::Written) => return Err(Fault::BadEscapeBare),
                }
            } else {
                high = h;
            }
            if low > high {
                return Err(Fault::BadRange(low, high));
            }
            push_lit_piece(chars, hs, at, high, out);
        } else {
            push_lit_piece(chars, q, at, low, out);
        }
        proof! {
            assert(class_scan(chars@, q as int, first0) == class_scan(chars@, at as int, false));
        }
    }
    Err(Fault::MissingBracket(i))
}

/// The pattern, read as RE2 reads it, and written to `out` as `regex` reads it, or why RE2
/// refuses it.
///
/// Proved (#4121): no pattern panics it or overflows it: every index stays inside the pattern,
/// the cursor moves on a character at a time, every count fits, and the product of the counts a
/// repetition nests in is held to RE2's 1,000 (`product`: it is `None` exactly when the product
/// is over it, so a group of groups cannot overflow it). When it takes the pattern, `out` is the
/// pattern rewritten piece by piece (`rewrites`): every literal character is kept, written as
/// `lit_code` of it, and what is syntax is written as `regex` reads it. And the pattern is
/// `products_ok` (every counted repetition, its count multiplied into those of the repetitions
/// it nests in, is at most `MAX_REPEAT`) and `balanced` (every group and class closed, no stray
/// `)`): an unclosed group is `Fault::MissingClose`, an unclosed class `Fault::MissingBracket`,
/// a product over the bound `Fault::RepetitionSize`. Both specs are what `scan` finds, a second
/// reader of the pattern which this one is tied to step by step; the theorem is that `Ok`
/// implies them, so a pattern that is not is refused, and not the converse (a pattern refused
/// for another reason, a bad escape say, is not covered).
#[verus_spec(r =>
    requires
        old(out)@.len() == 0,
    ensures
        r is Ok ==> rewrites(None, chars@, final(out)@) && products_ok(chars@) && balanced(chars@),
)]
#[expect(
    clippy::too_many_lines,
    reason = "one arm per kind of token, each with the step that ties it to the twin"
)]
pub fn read<S: Scripts>(chars: &[char], scripts: &mut S, out: &mut String) -> Result<(), Fault> {
    let len = chars.len();
    let mut cur = Frame::new();
    let mut stack: Vec<Frame> = Vec::new();
    let mut pending: Vec<char> = Vec::new();
    let mut gone = false;
    let mut i = 0;
    proof! {
        lemma_rewrites_empty(None);
        assert(chars@.take(0) =~= Seq::<char>::empty());
        assert(out@ =~= Seq::<char>::empty());
    }
    proof_decl! {
        let ghost target = scan(chars@, 0, frame0(), Seq::empty(), false, false);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            len == chars@.len(),
            i <= len,
            done(None, chars@, i as int, out@),
            frame_ok(cur),
            stack_ok(stack@),
            flag_text(pending@),
            pending@.len() == 0 || i > 0,
            gone ==> no_posix_end_from(chars@, i as int + 2),
            scan(chars@, i as int, cur, stack@, false, false) == target,
        decreases len - i,
    ))]
    while i < len {
        proof_decl! {
            let ghost cur0 = cur;
            let ghost stack0 = stack@;
            let ghost i0 = i;
        }
        let c = chars[i];
        if !(c == '*' || c == '+' || c == '?' || c == '{' || c == '(') {
            flush(chars, i, &mut pending, out);
        }
        if c == '(' {
            i = open(chars, i, &mut cur, &mut stack, &mut pending, out)?;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == ')' {
            // The group is what the enclosing group may repeat.
            let Some(mut parent) = stack.pop() else {
                return Err(Fault::UnexpectedClose);
            };
            push_raw(chars, i, out);
            parent.operand = true;
            parent.repeated = false;
            parent.last = cur.widest;
            if cur.widest > parent.widest {
                parent.widest = cur.widest;
            }
            cur = parent;
            i += 1;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '|' {
            push_raw(chars, i, out);
            cur.operand = false;
            cur.repeated = false;
            cur.last = 1;
            i += 1;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '*' || c == '+' || c == '?' {
            i = repeat(chars, i, &mut cur, out)?;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '{' {
            i = counted(chars, i, &mut cur, &mut pending, out)?;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '.' || c == '^' || c == '$' {
            push_raw(chars, i, out);
            atom(&mut cur);
            i += 1;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '[' {
            i = class(chars, i, scripts, &mut gone, out)?;
            atom(&mut cur);
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        } else if c == '\\' {
            if i + 1 < len && chars[i + 1] == 'Q' {
                i = quoted(chars, i, &mut cur, out);
                proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
            } else {
                match escape(chars, i, false, scripts, out)? {
                    (j, Esc::Char(ch)) => {
                        push_lit_piece(chars, i, j, ch, out);
                        i = j;
                    }
                    (j, Esc::Written) => {
                        i = j;
                    }
                }
                atom(&mut cur);
                proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
            }
        } else {
            push_lit_at(chars, i, c, out);
            atom(&mut cur);
            i += 1;
            proof! { lemma_scan_step(chars@, i0 as int, cur0, stack0, i as int, cur, stack@); }
        }
    }
    if !stack.is_empty() {
        return Err(Fault::MissingClose(0));
    }
    flush(chars, len, &mut pending, out);
    proof! {
        assert(chars@.take(len as int) =~= chars@);
        assert(scan(chars@, len as int, cur, stack@, false, false) == (false, false, false));
    }
    Ok(())
}

/// `\Q…\E` at `i`: everything to the `\E` (or the end) is literal. The index after it.
#[verus_spec(r =>
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '\\',
        chars@[i + 1] == 'Q',
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
    ensures
        i + 2 <= r <= chars@.len(),
        done(None, chars@, r as int, final(out)@),
        frame_ok(*final(cur)),
        quote_step(chars@, i as int, *old(cur)) == (r as int, *final(cur)),
)]
fn quoted(chars: &[char], i: usize, cur: &mut Frame, out: &mut String) -> usize {
    let len = chars.len();
    proof! {
        assert(chars@.subrange(i as int, i + 2) =~= seq!['\\', 'Q']);
        lemma_piece(None, chars@, i as int, i + 2, out@, Seq::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
        lemma_find_qe_bounds(chars@, i as int + 2);
    }
    let mut at = i + 2;
    let mut any = false;
    let mut closed = false;
    proof_decl! { let ghost end = find_qe(chars@, i as int + 2); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 2 <= at <= len == chars@.len(),
            done(None, chars@, at as int, out@),
            frame_ok(*cur),
            closed ==> (at == end + 2 && end + 2 <= len),
            !closed ==> (at <= end && find_qe(chars@, at as int) == end),
            any == ((if closed { end } else { at as int }) > i + 2),
            *cur == (if any { atomed(*old(cur)) } else { *old(cur) }),
        decreases len - at + (if closed { 0int } else { 1int }),
    ))]
    while at < len && !closed {
        if chars[at] == '\\' && at + 1 < len && chars[at + 1] == 'E' {
            proof! {
                assert(find_qe(chars@, at as int) == at as int);
                assert(chars@.subrange(at as int, at + 2) =~= seq!['\\', 'E']);
                lemma_piece(None, chars@, at as int, at + 2, out@, Seq::empty());
                assert(out@ + Seq::<char>::empty() =~= out@);
            }
            at += 2;
            closed = true;
        } else {
            push_lit_at(chars, at, chars[at], out);
            atom(cur);
            any = true;
            proof! {
                assert(find_qe(chars@, at as int) == find_qe(chars@, at as int + 1));
                lemma_find_qe_bounds(chars@, at as int + 1);
            }
            at += 1;
        }
    }
    if !any {
        cur.repeated = false;
    }
    at
}

verus! {

/// The names RE2 knows beyond its categories: the host says whether a `\p{Name}` of the shape
/// of a script is one it knows (`super::Re2Scripts`: RE2's own list).
pub trait Scripts {
    /// Whether `chars[from..to]` names a script.
    fn known(&mut self, chars: &[char], from: usize, to: usize) -> (r: bool);
}

#[cfg(verus_keep_ghost)]
use super::{hex, is_octal, is_octal_escape, octal};

/// The flag group read up to its closing character `chars[end]`: its text is `(?`, the flags on,
/// `-` and the flags off when there are any, and the closing character, so it is a `flag_open`
/// when that is `:` and a `flag_set` when it is `)`.
proof fn lemma_flag_piece(
    chars: Seq<char>,
    i: int,
    end: int,
    on: Seq<char>,
    off: Seq<char>,
    negated: bool,
)
    requires
        0 <= i,
        i + 2 <= end < chars.len(),
        chars[i] == '(',
        chars[i + 1] == '?',
        chars.subrange(i + 2, end) == on + (if negated {
            seq!['-'] + off
        } else {
            Seq::empty()
        }),
        !negated ==> off.len() == 0,
        negated ==> off.len() > 0,
        forall|k: int| i + 2 <= k < end ==> flag_letter(#[trigger] chars[k]) || chars[k] == '-',
    ensures
        ({
            let piece = chars.subrange(i, end + 1);
            let dash = if off.len() > 0 {
                seq!['-'] + off
            } else {
                Seq::empty()
            };
            &&& piece =~= seq!['(', '?'] + on + dash + seq![chars[end]]
            &&& chars[end] == ':' ==> flag_open(piece)
            &&& chars[end] == ')' ==> flag_set(piece)
        }),
{
    let piece = chars.subrange(i, end + 1);
    let dash = if off.len() > 0 {
        seq!['-'] + off
    } else {
        Seq::empty()
    };
    let sub = chars.subrange(i + 2, end);
    assert(sub =~= on + dash);
    assert(chars.subrange(i, i + 2) =~= seq!['(', '?']);
    assert(piece =~= chars.subrange(i, i + 2) + sub + seq![chars[end]]);
    assert(piece.last() == chars[end]);
    assert forall|k: int| 2 <= k < piece.len() - 1 implies flag_letter(#[trigger] piece[k])
        || piece[k] == '-' by {
        assert(piece[k] == chars[i + k]);
    }
}

/// A frame whose products are within RE2's bound.
closed spec fn frame_ok(f: Frame) -> bool {
    f.last <= MAX_REPEAT && f.widest <= MAX_REPEAT
}

/// Every frame on the stack is within the bound.
closed spec fn stack_ok(s: Seq<Frame>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> frame_ok(#[trigger] s[k])
}

/// What the strict reader writes for a piece of the pattern, and nothing else (a piece it
/// sets a flag group aside after, `(?i)`, is written late: `renders` in the parent module):
/// - a literal character as `lit_code` of it (`a` as itself, `[` as `\x{5B}`), and an escape
///   that names one (`\.`, `\n`, `\012`, `\x41`) as `lit_code` of what it names: never raw;
/// - one character of syntax as itself (`raw_char`): `(` `)` `|` `.` `^` `$` `*` `+` `?`,
///   and a class's `[`, `]` and range `-`;
/// - a lazy operator (`*?`), a class escape (`\d`, `\b`) and a POSIX class (`[:alpha:]`) as
///   written; `\C` as `(?s:.)`;
/// - `\pL`, `\p{Greek}`, `\p{^Lu}` as `\p{L}`, `\p{Greek}`, `\P{Lu}` (the name's letters);
/// - a counted repetition `{n}`, `{n,}`, `{n,m}` and a lazy `?` as `{n}`... of the same shape;
/// - a group's opening `(?i-s:` as written, a named group's `(?P<name>` as `(`, and flags
///   `(?i)` as nothing, for now;
/// - the `\Q` and `\E` that quote the characters between them as nothing.
pub open spec fn renders_strict(piece: Seq<char>, out: Seq<char>) -> bool {
    ||| piece.len() == 1 && out == lit_code(piece[0] as u32 as nat)
    ||| exists|code: nat| #[trigger] lit_escape(piece, code) && out == lit_code(code)
    ||| piece.len() == 1 && raw_char(piece[0]) && out == piece
    ||| piece.len() == 2 && rep_op_char(piece[0]) && piece[1] == '?' && out == piece
    ||| class_escape(piece) && out == piece
    ||| piece == seq!['\\', 'C'] && out == seq!['(', '?', 's', ':', '.', ')']
    ||| prop_piece(piece, out)
    ||| count_text(piece) && count_text(out)
    ||| flag_open(piece) && out == piece
    ||| flag_set(piece) && out.len() == 0
    ||| named_open(piece) && out == seq!['(']
    ||| posix_piece(piece) && out == piece
    ||| (piece == seq!['\\', 'Q'] || piece == seq!['\\', 'E']) && out.len() == 0
}

/// The characters of the groups `(?i)`, `(?-s)`: text the strict reader writes late.
pub open spec fn flag_text(s: Seq<char>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> flag_char(#[trigger] s[k])
}

/// `v` as a literal of the normalised pattern the strict reader writes: an ASCII letter or
/// digit as itself, anything else as `\x{H}`.
pub open spec fn lit_code(v: nat) -> Seq<char> {
    if (48 <= v && v <= 57) || (65 <= v && v <= 90) || (97 <= v && v <= 122) {
        seq![(v as u8) as char]
    } else {
        hex(true, v)
    }
}

/// `piece` is an escape that names the code point `code`: a backslash and an ASCII character
/// that is no letter or digit (itself), a control escape (`\n` is 10), an octal escape (its
/// value), or `\x41`, `\x{263A}` (whose value is held by the differential tests, not by the
/// proof).
pub open spec fn lit_escape(piece: Seq<char>, code: nat) -> bool {
    ||| piece.len() == 2 && piece[0] == '\\' && code == piece[1] as u32 as nat && (piece[1] as u32)
        < 128 && !is_alnum(piece[1])
    ||| piece.len() == 2 && piece[0] == '\\' && ctrl_escape_char(piece[1]) && code == control_code(
        piece[1],
    )
    ||| is_octal_escape(piece) && code == octal(piece.drop_first())
    ||| piece.len() >= 4 && piece[0] == '\\' && piece[1] == 'x'
}

/// The value of a hexadecimal digit, in either case, or `None` for any other character.
pub open spec fn hex_digit_of(c: char) -> Option<nat> {
    if '0' <= c && c <= '9' {
        Some((c as u32 - 48) as nat)
    } else if 'a' <= c && c <= 'f' {
        Some((c as u32 - 97 + 10) as nat)
    } else if 'A' <= c && c <= 'F' {
        Some((c as u32 - 65 + 10) as nat)
    } else {
        None
    }
}

/// The code point of a control escape's letter.
pub open spec fn control_code(c: char) -> nat {
    match c {
        'a' => 7,
        'f' => 12,
        'n' => 10,
        'r' => 13,
        't' => 9,
        'v' => 11,
        _ => 0,
    }
}

/// A character of a flag group.
pub open spec fn flag_char(c: char) -> bool {
    matches!(c, '(' | '?' | ')' | 'i' | 'm' | 's' | 'U' | '-')
}

/// A flag RE2 has.
pub open spec fn flag_letter(c: char) -> bool {
    matches!(c, 'i' | 'm' | 's' | 'U')
}

/// The letter of a control escape.
pub open spec fn ctrl_escape_char(c: char) -> bool {
    matches!(c, 'a' | 'f' | 'n' | 'r' | 't' | 'v')
}

/// The letter after a backslash that makes a class or an assertion, written as it is.
pub open spec fn class_escape_char(c: char) -> bool {
    matches!(c, 'd' | 'D' | 's' | 'S' | 'w' | 'W' | 'A' | 'z' | 'b' | 'B')
}

/// A class escape or an assertion: `\d`, `\W`, `\b`.
pub open spec fn class_escape(p: Seq<char>) -> bool {
    p.len() == 2 && p[0] == '\\' && class_escape_char(p[1])
}

/// A repetition operator.
pub open spec fn rep_op_char(c: char) -> bool {
    matches!(c, '*' | '+' | '?')
}

/// A character of syntax the reader writes as it is.
pub open spec fn raw_char(c: char) -> bool {
    matches!(c, '(' | ')' | '|' | '.' | '^' | '$' | '[' | ']' | '-' | '*' | '+' | '?')
}

/// An ASCII letter or digit.
pub open spec fn is_alnum(c: char) -> bool {
    ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
}

/// An ASCII digit.
pub open spec fn is_digit(c: char) -> bool {
    '0' <= c && c <= '9'
}

/// A character of a property's name: an ASCII letter or `_`.
pub open spec fn name_char(c: char) -> bool {
    ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z') || c == '_'
}

/// Every character of `s` is a digit.
pub open spec fn all_digits(s: Seq<char>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> is_digit(#[trigger] s[k])
}

/// Every character of `s` is a character of a property's name.
pub open spec fn all_names(s: Seq<char>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> name_char(#[trigger] s[k])
}

/// `{lo}`, `{lo,}`, `{lo,hi}`: the text of a counted repetition without its lazy `?`.
pub open spec fn count_shape(lo: Seq<char>, hi: Seq<char>, comma: bool) -> Seq<char> {
    seq!['{'] + lo + (if comma {
        seq![','] + hi
    } else {
        Seq::empty()
    }) + seq!['}']
}

/// `s` is `{n}`, `{n,}` or `{n,m}`: digits, an optional comma and digits.
pub open spec fn count_core(s: Seq<char>) -> bool {
    exists|lo: Seq<char>, hi: Seq<char>, comma: bool| #[trigger]
        count_shape(lo, hi, comma) == s && lo.len() >= 1 && all_digits(lo) && all_digits(hi) && (
        comma || hi.len() == 0)
}

/// The text of a counted repetition: `{n}`, `{n,}` or `{n,m}`, and an optional lazy `?`.
pub open spec fn count_text(s: Seq<char>) -> bool {
    count_core(s) || (s.len() >= 1 && s.last() == '?' && count_core(s.drop_last()))
}

/// The digit `d` (below ten) as a character.
pub open spec fn digit_char(d: nat) -> char {
    ((48 + d) as u8) as char
}

/// `v` in decimal.
pub open spec fn dec_digits(v: nat) -> Seq<char>
    decreases v,
{
    if v < 10 {
        seq![digit_char(v)]
    } else {
        dec_digits(v / 10).push(digit_char(v % 10))
    }
}

/// The upper bound of a repetition as a number, when it has one.
pub open spec fn opt_nat(h: Option<u32>) -> Option<nat> {
    match h {
        Some(v) => Some(v as nat),
        None => None,
    }
}

/// What the strict reader writes for a repetition of these bounds: `{n}` when both are `n`.
pub open spec fn count_out(low: nat, high: Option<nat>, lazy: bool) -> Seq<char> {
    seq!['{'] + dec_digits(low) + (match high {
        Some(h) => if h != low {
            seq![','] + dec_digits(h)
        } else {
            Seq::empty()
        },
        None => seq![','],
    }) + seq!['}'] + (if lazy {
        seq!['?']
    } else {
        Seq::empty()
    })
}

/// `dec_digits` is a non-empty run of digits.
proof fn lemma_dec_digits(v: nat)
    ensures
        dec_digits(v).len() >= 1,
        all_digits(dec_digits(v)),
    decreases v,
{
    if v >= 10 {
        lemma_dec_digits(v / 10);
        let d = dec_digits(v / 10);
        let all = dec_digits(v);
        assert forall|k: int| 0 <= k < all.len() implies is_digit(#[trigger] all[k]) by {
            if k < d.len() {
                assert(all[k] == d[k]);
            } else {
                assert(all[k] == digit_char(v % 10));
            }
        }
    } else {
        assert(is_digit(dec_digits(v)[0]));
    }
}

/// What `count_out` writes is the text of a counted repetition.
proof fn lemma_count_out(low: nat, high: Option<nat>, lazy: bool)
    ensures
        count_text(count_out(low, high, lazy)),
{
    lemma_dec_digits(low);
    let lo = dec_digits(low);
    let (hi, comma) = match high {
        Some(h) => if h != low {
            lemma_dec_digits(h);
            (dec_digits(h), true)
        } else {
            (Seq::<char>::empty(), false)
        },
        None => (Seq::<char>::empty(), true),
    };
    let core = count_shape(lo, hi, comma);
    assert(count_core(core));
    let all = count_out(low, high, lazy);
    if lazy {
        assert(all =~= core.push('?'));
        assert(all.drop_last() =~= core);
    } else {
        assert(all =~= core);
    }
}

/// `(?i-s:`: a group that sets flags.
pub open spec fn flag_open(p: Seq<char>) -> bool {
    &&& p.len() >= 3
    &&& p[0] == '(' && p[1] == '?' && p.last() == ':'
    &&& forall|k: int| 2 <= k < p.len() - 1 ==> flag_letter(#[trigger] p[k]) || p[k] == '-'
}

/// `(?i)`: flags that stay set from here on, a group's body or the rest of the pattern.
pub open spec fn flag_set(p: Seq<char>) -> bool {
    &&& p.len() >= 3
    &&& p[0] == '(' && p[1] == '?' && p.last() == ')'
    &&& forall|k: int| 2 <= k < p.len() - 1 ==> flag_letter(#[trigger] p[k]) || p[k] == '-'
}

/// Where a named group's name starts: after `(?<` or `(?P<`.
pub open spec fn name_from(p: Seq<char>) -> int {
    if p[2] == '<' {
        3
    } else {
        4
    }
}

/// `(?<name>` or `(?P<name>`: a named group's opening, its name not empty and ended by the
/// first `>`.
pub open spec fn named_open(p: Seq<char>) -> bool {
    &&& p.len() >= 5
    &&& p[0] == '(' && p[1] == '?' && p.last() == '>'
    &&& p[2] == '<' || (p[2] == 'P' && p[3] == '<')
    &&& name_from(p) < p.len() - 1
    &&& forall|k: int| name_from(p) <= k < p.len() - 1 ==> #[trigger] p[k] != '>'
}

/// `[:alpha:]`, `[:^alpha:]`: a POSIX class inside a class.
pub open spec fn posix_piece(p: Seq<char>) -> bool {
    &&& p.len() >= 5
    &&& p[0] == '[' && p[1] == ':' && p[p.len() - 2] == ':' && p[p.len() - 1] == ']'
    &&& forall|k: int|
        2 <= k < p.len() - 2 ==> ('a' <= #[trigger] p[k] <= 'z') || (k == 2 && p[k] == '^')
}

/// `name` is the name of the property `piece` is: `\pL`, `\p{Greek}` or `\p{^Lu}`.
pub open spec fn prop_name(piece: Seq<char>, name: Seq<char>) -> bool {
    &&& piece.len() >= 3
    &&& piece[0] == '\\' && (piece[1] == 'p' || piece[1] == 'P')
    &&& (piece.len() == 3 && name == seq![piece[2]]) || (piece.len() >= 4 && piece[2] == '{'
        && piece.last() == '}' && (name == piece.subrange(3, piece.len() - 1) || (piece.len() >= 5
        && piece[3] == '^' && name == piece.subrange(4, piece.len() - 1))))
}

/// `\p{name}` or `\P{name}`.
pub open spec fn prop_out(pc: char, name: Seq<char>) -> Seq<char> {
    seq!['\\', pc, '{'] + name + seq!['}']
}

/// A property `piece` (`\pL`, `\p{Greek}`, `\p{^Lu}`) written as `\p{name}` or `\P{name}`, `name`
/// a name of letters and `_`.
pub open spec fn prop_piece(piece: Seq<char>, out: Seq<char>) -> bool {
    exists|pc: char, name: Seq<char>| #[trigger]
        prop_out(pc, name) == out && (pc == 'p' || pc == 'P') && name.len() >= 1 && all_names(name)
            && prop_name(piece, name)
}

/// Flag groups the strict reader set aside, written after the last piece it wrote.
proof fn lemma_flush(chars: Seq<char>, i: int, out: Seq<char>, post: Seq<char>)
    requires
        0 <= i <= chars.len(),
        rewrites(None, chars.take(i), out),
        flag_text(post),
        post.len() == 0 || i > 0,
    ensures
        rewrites(None, chars.take(i), out + post),
{
    if post.len() == 0 {
        assert(out + post =~= out);
    } else {
        let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>| #[trigger]
            rewritten_by(None, ps, os, chars.take(i), out);
        assert(ps.len() > 0) by {
            if ps.len() == 0 {
                assert(concat(ps) =~= Seq::<char>::empty());
                assert(chars.take(i).len() == i);
                assert(false);
            }
        }
        let n = ps.len() - 1;
        let os2 = os.drop_last().push(os.last() + post);
        assert(os.drop_last().push(os.last()) =~= os);
        assert(concat(os2) =~= concat(os) + post) by {
            assert(os2.drop_last() =~= os.drop_last());
        }
        assert forall|k: int| 0 <= k < ps.len() implies renders(None, #[trigger] ps[k], os2[k]) by {
            if k < n {
                assert(os2[k] == os[k]);
            } else {
                let (o, p0) = choose|o: Seq<char>, p0: Seq<char>|
                    #![trigger renders_strict(ps[k], o), flag_text(p0)]
                    os[k] == o + p0 && flag_text(p0) && renders_strict(ps[k], o);
                assert(os2[k] == os[k] + post);
                assert(os[k] + post =~= o + (p0 + post));
                assert(flag_text(p0.add(post))) by {
                    assert forall|m: int| 0 <= m < p0.add(post).len() implies flag_char(
                        #[trigger] p0.add(post)[m],
                    ) by {
                        if m < p0.len() {
                            assert(p0.add(post)[m] == p0[m]);
                        } else {
                            assert(p0.add(post)[m] == post[m - p0.len()]);
                        }
                    }
                }
            }
        }
        assert(rewritten_by(None, ps, os2, chars.take(i), out + post));
    }
}

// ---- What `read` accepts, read off the pattern alone ----
//
// `scan` reads the pattern a second time, as a spec: the same cursor, the same frames, but no
// output and no errors. Where `read` refuses a pattern for a reason this twin has no use for (a
// bad escape, a look-around) the twin guesses and goes on: `read`'s proof only ever ties the two
// where `read` accepts, one step at a time (`step`), so the twin's answer for a pattern `read`
// refuses is never used. `products_ok` and `balanced` are what the twin finds; the theorem is
// that `read` accepting a pattern implies both.
/// The frame the pattern, and every group, starts in.
closed spec fn frame0() -> Frame {
    Frame { operand: false, repeated: false, from: 0, last: 1, widest: 1 }
}

/// The frame after something that can be repeated is read (`atom`).
closed spec fn atomed(f: Frame) -> Frame {
    Frame { operand: true, repeated: false, last: 1, ..f }
}

/// The frame a group is pushed with when it opens (`push_frame`).
closed spec fn opened(f: Frame) -> Frame {
    Frame { repeated: false, ..f }
}

/// The value of the digits `chars[from..to]`, as `integer` computes it: a digit is added only
/// while the value is under 10^8, which only matters past nine digits, where `integer_at` is
/// `None`.
closed spec fn num(chars: Seq<char>, from: int, to: int) -> nat
    decreases to - from,
{
    if to <= from {
        0
    } else {
        let p = num(chars, from, to - 1);
        if p < 100_000_000 {
            p * 10 + ((chars[to - 1] as int - 48) as nat)
        } else {
            p
        }
    }
}

/// The index after the digits that start at `from`.
closed spec fn digits_end(chars: Seq<char>, from: int) -> int
    decreases chars.len() - from,
{
    if from >= chars.len() {
        chars.len() as int
    } else if is_digit(chars[from]) {
        digits_end(chars, from + 1)
    } else {
        from
    }
}

/// `integer`'s answer: the value of the one to nine digits that start at `from` (no leading
/// zero but `0` itself) and the index after them.
closed spec fn integer_at(chars: Seq<char>, from: int) -> Option<(nat, int)> {
    let end = digits_end(chars, from);
    if end - from == 0 || end - from > 9 || (end - from > 1 && chars[from] == '0') {
        None
    } else {
        Some((num(chars, from, end), end))
    }
}

/// `bounds`' answer: the counts of the `{n}`, `{n,}` or `{n,m}` whose digits start at `from`,
/// and the index after its `}`.
closed spec fn bounds_at(chars: Seq<char>, from: int) -> Option<(nat, Option<nat>, int)> {
    match integer_at(chars, from) {
        None => None,
        Some((low, at)) => {
            if at < chars.len() && chars[at] == '}' {
                Some((low, Some(low), at + 1))
            } else if at < chars.len() && chars[at] == ',' {
                if at + 1 < chars.len() && chars[at + 1] == '}' {
                    Some((low, None, at + 2))
                } else {
                    match integer_at(chars, at + 1) {
                        None => None,
                        Some((high, next)) => {
                            if next < chars.len() && chars[next] == '}' {
                                Some((low, Some(high), next + 1))
                            } else {
                                None
                            }
                        },
                    }
                }
            } else {
                None
            }
        },
    }
}

/// The index after the octal digits (at most three) that follow the backslash at `i`.
closed spec fn oct_n(chars: Seq<char>, i: int) -> int {
    if i + 1 < chars.len() && is_octal(chars[i + 1]) {
        if i + 2 < chars.len() && is_octal(chars[i + 2]) {
            if i + 3 < chars.len() && is_octal(chars[i + 3]) {
                3
            } else {
                2
            }
        } else {
            1
        }
    } else {
        0
    }
}

/// The index after the escape that starts with the backslash at `i`. Where `escape` refuses it,
/// any index will do.
closed spec fn esc_end(chars: Seq<char>, i: int) -> int {
    if i + 1 >= chars.len() {
        chars.len() as int
    } else {
        let c = chars[i + 1];
        if is_octal(c) {
            i + 1 + oct_n(chars, i)
        } else if c == 'x' {
            if i + 2 < chars.len() && chars[i + 2] == '{' {
                find_from(chars, i + 3, '}') + 1
            } else {
                i + 4
            }
        } else if c == 'p' || c == 'P' {
            if i + 2 < chars.len() && chars[i + 2] == '{' {
                find_from(chars, i + 3, '}') + 1
            } else {
                i + 3
            }
        } else {
            i + 2
        }
    }
}

/// Whether the escape at `i` is a `\x` or a `\p`, which more text spells out.
closed spec fn spelled_out(chars: Seq<char>, i: int) -> bool {
    i + 1 < chars.len() && (chars[i + 1] == 'x' || chars[i + 1] == 'p' || chars[i + 1] == 'P')
}

/// Why RE2 refuses the escape at `i` (no `\x` or `\p`), or `None` when it takes it:
/// - `\0`, and `\1` to `\7` before another octal digit, are octal; `\1` to `\7` alone would be a
///   back-reference, which RE2 lacks, and so are `\8` and `\9`;
/// - a control escape (`\n`), a class (`\d`) and an ASCII character that is no letter or digit
///   are taken anywhere, an assertion (`\b`) and `\C` outside a class only;
/// - any other character has no escape, and the end of the pattern has no character.
closed spec fn escape_fault(chars: Seq<char>, i: int, in_class: bool) -> Option<Fault> {
    if i + 1 >= chars.len() {
        Some(Fault::TrailingBackslash)
    } else {
        let c = chars[i + 1];
        let taken = if is_octal(c) {
            c == '0' || oct_n(chars, i) >= 2
        } else {
            ctrl_escape_char(c) || matches!(c, 'd' | 'D' | 's' | 'S' | 'w' | 'W') || (!in_class
                && matches!(c, 'A' | 'z' | 'b' | 'B' | 'C')) || ((c as u32) < 128 && !is_alnum(c))
        };
        if taken {
            None
        } else {
            Some(Fault::BadEscape(c))
        }
    }
}

/// Whether the escape at `i` is a class or a property, which a range cannot start from.
closed spec fn esc_written(chars: Seq<char>, i: int) -> bool {
    i + 1 < chars.len() && (chars[i + 1] == 'd' || chars[i + 1] == 'D' || chars[i + 1] == 's'
        || chars[i + 1] == 'S' || chars[i + 1] == 'w' || chars[i + 1] == 'W' || chars[i + 1] == 'p'
        || chars[i + 1] == 'P')
}

/// The index after the class whose items start at `at` (`first`: no item read yet, so a `]` is
/// an item): the index after its closing `]`, or one past the length when it has none.
closed spec fn class_scan(chars: Seq<char>, at: int, first: bool) -> int
    decreases chars.len() - at,
{
    let len = chars.len();
    if at >= len {
        (len + 1) as int
    } else {
        let c = chars[at];
        if c == ']' && !first {
            at + 1
        } else if c == '[' && at + 1 < len && chars[at + 1] == ':' && posix_from(chars, at + 2)
            < len {
            let next = posix_from(chars, at + 2) + 2;
            if at < next && next <= len {
                class_scan(chars, next, false)
            } else {
                (len + 1) as int
            }
        } else {
            let low_end = if c == '\\' {
                esc_end(chars, at)
            } else {
                at + 1
            };
            let ranged = !(c == '\\' && esc_written(chars, at)) && len - low_end > 1
                && chars[low_end] == '-' && chars[low_end + 1] != ']';
            let next = if ranged {
                if chars[low_end + 1] == '\\' {
                    esc_end(chars, low_end + 1)
                } else {
                    low_end + 2
                }
            } else {
                low_end
            };
            if at < next && next <= len {
                class_scan(chars, next, false)
            } else {
                (len + 1) as int
            }
        }
    }
}

/// Where the items of the class that the `[` at `i` opens start: after its `^`, if it has one.
closed spec fn class_start(chars: Seq<char>, i: int) -> int {
    if i + 1 < chars.len() && chars[i + 1] == '^' {
        i + 2
    } else {
        i + 1
    }
}

/// The index after the class that the `[` at `i` opens.
closed spec fn class_end(chars: Seq<char>, i: int) -> int {
    class_scan(chars, class_start(chars, i), true)
}

/// The index of the `\E` at or after `from` that ends a `\Q`, or the length.
closed spec fn find_qe(chars: Seq<char>, from: int) -> int
    decreases chars.len() - from,
{
    if from >= chars.len() {
        chars.len() as int
    } else if chars[from] == '\\' && from + 1 < chars.len() && chars[from + 1] == 'E' {
        from
    } else {
        find_qe(chars, from + 1)
    }
}

/// The index after the `\Q..\E` at `i`, and the frame after it: each character between them is
/// something that can be repeated; with none, only the repetition that came last is over.
closed spec fn quote_step(chars: Seq<char>, i: int, cur: Frame) -> (int, Frame) {
    let end = find_qe(chars, i + 2);
    let j = if end < chars.len() {
        end + 2
    } else {
        chars.len() as int
    };
    (
        j,
        if end > i + 2 {
            atomed(cur)
        } else {
            Frame { repeated: false, ..cur }
        },
    )
}

/// The index after the repetition operator at `i` (`*`, `+`, `?` and a lazy `?`), and the frame
/// after it.
closed spec fn rep_step(chars: Seq<char>, i: int, cur: Frame) -> (int, Frame) {
    (
        if i + 1 < chars.len() && chars[i + 1] == '?' {
            i + 2
        } else {
            i + 1
        },
        Frame { repeated: true, from: i as usize, ..cur },
    )
}

/// The index after the `{` at `i`, the frame after it, and whether its count, alone or
/// multiplied into the counts it nests in, is over RE2's bound: a repetition (`{n}`, `{n,}`,
/// `{n,m}` and a lazy `?`) or a literal `{`. A count of 0 repeats nothing and keeps the
/// product, as RE2's walker skips it.
closed spec fn counted_step(chars: Seq<char>, i: int, cur: Frame) -> (int, Frame, bool) {
    match bounds_at(chars, i + 1) {
        None => (i + 1, atomed(cur), false),
        Some((low, high, end)) => {
            let j = if end < chars.len() && chars[end] == '?' {
                end + 1
            } else {
                end
            };
            let times = match high {
                Some(h) => h,
                None => low,
            };
            let big = low > MAX_REPEAT || (high matches Some(h) && h > MAX_REPEAT) || (times > 0
                && cur.last * times > MAX_REPEAT);
            if big {
                (j, cur, true)
            } else {
                let p = if times > 0 {
                    (cur.last * times) as nat
                } else {
                    cur.last as nat
                };
                (
                    j,
                    Frame {
                        last: p as u32,
                        widest: if p > cur.widest {
                            p as u32
                        } else {
                            cur.widest
                        },
                        repeated: true,
                        from: i as usize,
                        ..cur
                    },
                    false,
                )
            }
        },
    }
}

/// Why RE2 refuses the `{` at `i`, in the order it looks, or `None` when it takes it (a literal
/// `{` always): a repetition of a repetition; a bound over `MAX_REPEAT`, or an upper bound below
/// the lower one (`{3,2}`); nothing to repeat; a product with the counts it nests in over
/// `MAX_REPEAT`. The span is the repetition's, its lazy `?` in it.
closed spec fn counted_fault(chars: Seq<char>, i: int, cur: Frame) -> Option<Fault> {
    match bounds_at(chars, i + 1) {
        None => None,
        Some((low, high, end)) => {
            let to = if end < chars.len() && chars[end] == '?' {
                (end + 1) as usize
            } else {
                end as usize
            };
            let times = match high {
                Some(h) => h,
                None => low,
            };
            if cur.repeated {
                Some(Fault::BadRepetition(cur.from, to))
            } else if low > MAX_REPEAT || (high matches Some(h) && (h > MAX_REPEAT || h < low)) {
                Some(Fault::RepetitionSize(i as usize, to))
            } else if !cur.operand {
                Some(Fault::NoArgument(i as usize, to))
            } else if cur.last * times > MAX_REPEAT {
                Some(Fault::RepetitionSize(i as usize, to))
            } else {
                None
            }
        },
    }
}

/// The index of the first `:` or `)` at or after `from` (what ends a flag group), or the length.
closed spec fn flag_end(chars: Seq<char>, from: int) -> int
    decreases chars.len() - from,
{
    if from >= chars.len() {
        chars.len() as int
    } else if chars[from] == ':' || chars[from] == ')' {
        from
    } else {
        flag_end(chars, from + 1)
    }
}

/// One step of the twin: the cursor after it, the frame and stack, whether a count went over
/// the bound, and whether a `)` had no group to close.
#[expect(dead_code, reason = "a ghost type of the twin: a normal build erases its uses")]
ghost struct Step {
    j: int,
    cur: Frame,
    stack: Seq<Frame>,
    big: bool,
    stray: bool,
}

/// The `(` at `i`: a group (pushed) or flags (`(?i)`, not).
closed spec fn open_step(chars: Seq<char>, i: int, cur: Frame, stack: Seq<Frame>) -> Step {
    let len = chars.len();
    let pushed = Step {
        j: i + 1,
        cur: frame0(),
        stack: stack.push(opened(cur)),
        big: false,
        stray: false,
    };
    if i + 1 >= len || chars[i + 1] != '?' {
        pushed
    } else if i + 3 < len && chars[i + 2] == 'P' && chars[i + 3] == '<' {
        Step { j: find_from(chars, i + 4, '>') + 1, ..pushed }
    } else if i + 2 < len && chars[i + 2] == '<' {
        Step { j: find_from(chars, i + 3, '>') + 1, ..pushed }
    } else {
        let end = flag_end(chars, i + 2);
        if end < len && chars[end] == ':' {
            Step { j: end + 1, ..pushed }
        } else {
            Step {
                j: end + 1,
                cur: Frame { repeated: false, ..cur },
                stack,
                big: false,
                stray: false,
            }
        }
    }
}

/// A step that only moves the cursor and the frame.
closed spec fn plain_step(stack: Seq<Frame>, j: int, cur: Frame) -> Step {
    Step { j, cur, stack, big: false, stray: false }
}

/// One step of the twin from the cursor `i` (below the length).
closed spec fn step(chars: Seq<char>, i: int, cur: Frame, stack: Seq<Frame>) -> Step {
    let c = chars[i];
    if c == '(' {
        open_step(chars, i, cur, stack)
    } else if c == ')' {
        if stack.len() == 0 {
            Step { j: i + 1, cur, stack, big: false, stray: true }
        } else {
            let parent = stack.last();
            Step {
                j: i + 1,
                cur: Frame {
                    operand: true,
                    repeated: false,
                    last: cur.widest,
                    widest: if cur.widest > parent.widest {
                        cur.widest
                    } else {
                        parent.widest
                    },
                    ..parent
                },
                stack: stack.drop_last(),
                big: false,
                stray: false,
            }
        }
    } else if c == '|' {
        plain_step(stack, i + 1, Frame { operand: false, repeated: false, last: 1, ..cur })
    } else if c == '*' || c == '+' || c == '?' {
        let (j, f) = rep_step(chars, i, cur);
        plain_step(stack, j, f)
    } else if c == '{' {
        let (j, f, big) = counted_step(chars, i, cur);
        Step { j, cur: f, stack, big, stray: false }
    } else if c == '[' {
        plain_step(stack, class_end(chars, i), atomed(cur))
    } else if c == '\\' {
        if i + 1 < chars.len() && chars[i + 1] == 'Q' {
            let (j, f) = quote_step(chars, i, cur);
            plain_step(stack, j, f)
        } else {
            plain_step(stack, esc_end(chars, i), atomed(cur))
        }
    } else {
        plain_step(stack, i + 1, atomed(cur))
    }
}

/// The twin's answer for the pattern from `i`: whether some count went over the bound, whether
/// some `)` had no group, and whether a group is left open (or the twin lost its place).
closed spec fn scan(
    chars: Seq<char>,
    i: int,
    cur: Frame,
    stack: Seq<Frame>,
    big: bool,
    stray: bool,
) -> (bool, bool, bool)
    decreases chars.len() - i,
{
    if i >= chars.len() {
        (big, stray, stack.len() > 0)
    } else {
        let s = step(chars, i, cur, stack);
        if i < s.j && s.j <= chars.len() {
            scan(chars, s.j, s.cur, s.stack, big || s.big, stray || s.stray)
        } else {
            (big, stray, true)
        }
    }
}

/// Every counted repetition of the pattern, with its count multiplied into the counts of the
/// repetitions it nests in, is at most `MAX_REPEAT` (RE2's `RepetitionWalker`: the count is
/// the upper bound, or the lower when there is none, and a 0 is skipped).
pub closed spec fn products_ok(chars: Seq<char>) -> bool {
    !scan(chars, 0, frame0(), Seq::empty(), false, false).0
}

/// Every group and class of the pattern is closed, and no `)` is without a group.
pub closed spec fn balanced(chars: Seq<char>) -> bool {
    let r = scan(chars, 0, frame0(), Seq::empty(), false, false);
    !r.1 && !r.2
}

/// A pattern with no `:]` from `from` has none for `posix_from` to find.
proof fn lemma_no_posix(chars: Seq<char>, from: int)
    requires
        0 <= from,
        no_posix_end_from(chars, from),
    ensures
        posix_from(chars, from) == chars.len(),
    decreases chars.len() - from,
{
    if from + 1 < chars.len() {
        lemma_no_posix(chars, from + 1);
    }
}

/// `find_qe` stays inside the pattern, and never before where it starts.
proof fn lemma_find_qe_bounds(chars: Seq<char>, from: int)
    requires
        0 <= from <= chars.len(),
    ensures
        from <= find_qe(chars, from) <= chars.len(),
    decreases chars.len() - from,
{
    if from < chars.len() {
        lemma_find_qe_bounds(chars, from + 1);
    }
}

/// `flag_end` finds the first `:` or `)`.
proof fn lemma_flag_end(chars: Seq<char>, from: int, at: int)
    requires
        0 <= from <= at < chars.len(),
        chars[at] == ':' || chars[at] == ')',
        forall|k: int| from <= k < at ==> chars[k] != ':' && chars[k] != ')',
    ensures
        flag_end(chars, from) == at,
    decreases at - from,
{
    if from < at {
        lemma_flag_end(chars, from + 1, at);
    }
}

/// The step of a `{n}` at `i` with no lazy `?`, `product` being `n` times what it nests: the
/// frame it leaves within the bound, and the refusal over it.
proof fn lemma_counted_exact(chars: Seq<char>, i: int, cur: Frame, n: nat, end: int, product: int)
    requires
        bounds_at(chars, i + 1) == Some((n, Some(n), end)),
        end < chars.len() ==> chars[end] != '?',
        1 <= n <= MAX_REPEAT,
        cur.widest <= cur.last,
        cur.last * n == product,
    ensures
        product <= MAX_REPEAT ==> counted_step(chars, i, cur) == (
            end,
            Frame {
                last: product as u32,
                widest: product as u32,
                repeated: true,
                from: i as usize,
                ..cur
            },
            false,
        ),
        product > MAX_REPEAT ==> counted_step(chars, i, cur) == (end, cur, true),
{
    assert(product >= cur.last) by (nonlinear_arith)
        requires
            cur.last * n == product,
            1 <= n,
            cur.last >= 0,
    ;
}

/// The twin on patterns whose answer is known: `(a{500}){3}` and `(a{2}){501}` are over RE2's
/// bound (its walker divides 1000 by 3, then by 500), `(a{2}){5}` is not; a `)` alone, an
/// unclosed group and an unclosed class are not balanced, and `(a|[]])\)` is.
proof fn lemma_scan_example_nested_over()
    ensures
        !products_ok(seq!['(', 'a', '{', '5', '0', '0', '}', ')', '{', '3', '}']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    let s = seq!['(', 'a', '{', '5', '0', '0', '}', ')', '{', '3', '}'];
    let f0 = frame0();
    let e = Seq::<Frame>::empty();
    let pushed = e.push(opened(f0));
    lemma_scan_step(s, 0, f0, e, 1, f0, pushed);
    lemma_scan_step(s, 1, f0, pushed, 2, atomed(f0), pushed);
    let f2 = Frame { last: 500, widest: 500, repeated: true, from: 2, ..atomed(f0) };
    assert(bounds_at(s, 3) == Some((500nat, Some(500nat), 7int)));
    assert(f0.last * 500 == 500) by (nonlinear_arith)
        requires
            f0.last == 1,
    ;
    lemma_counted_exact(s, 2, atomed(f0), 500, 7, 500);
    lemma_scan_step(s, 2, atomed(f0), pushed, 7, f2, pushed);
    let f7 = Frame { operand: true, repeated: false, last: 500, widest: 500, ..opened(f0) };
    assert(pushed.last() == opened(f0));
    assert(pushed.drop_last() =~= e);
    lemma_scan_step(s, 7, f2, pushed, 8, f7, e);
    assert(bounds_at(s, 9) == Some((3nat, Some(3nat), 11int)));
    assert(f7.last * 3 == 1500) by (nonlinear_arith)
        requires
            f7.last == 500,
    ;
    lemma_counted_exact(s, 8, f7, 3, 11, 1500);
    reveal_with_fuel(scan, 2);
    assert(scan(s, 8, f7, e, false, false).0);
}

proof fn lemma_scan_example_nested_over_by_one()
    ensures
        !products_ok(seq!['(', 'a', '{', '2', '}', ')', '{', '5', '0', '1', '}']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    let s = seq!['(', 'a', '{', '2', '}', ')', '{', '5', '0', '1', '}'];
    let f0 = frame0();
    let e = Seq::<Frame>::empty();
    let pushed = e.push(opened(f0));
    lemma_scan_step(s, 0, f0, e, 1, f0, pushed);
    lemma_scan_step(s, 1, f0, pushed, 2, atomed(f0), pushed);
    let f2 = Frame { last: 2, widest: 2, repeated: true, from: 2, ..atomed(f0) };
    assert(bounds_at(s, 3) == Some((2nat, Some(2nat), 5int)));
    assert(f0.last * 2 == 2) by (nonlinear_arith)
        requires
            f0.last == 1,
    ;
    lemma_counted_exact(s, 2, atomed(f0), 2, 5, 2);
    lemma_scan_step(s, 2, atomed(f0), pushed, 5, f2, pushed);
    let f5 = Frame { operand: true, repeated: false, last: 2, widest: 2, ..opened(f0) };
    assert(pushed.last() == opened(f0));
    assert(pushed.drop_last() =~= e);
    lemma_scan_step(s, 5, f2, pushed, 6, f5, e);
    assert(bounds_at(s, 7) == Some((501nat, Some(501nat), 11int)));
    assert(f5.last * 501 == 1002) by (nonlinear_arith)
        requires
            f5.last == 2,
    ;
    lemma_counted_exact(s, 6, f5, 501, 11, 1002);
    reveal_with_fuel(scan, 2);
    assert(scan(s, 6, f5, e, false, false).0);
}

proof fn lemma_scan_example_nested_within()
    ensures
        products_ok(seq!['(', 'a', '{', '2', '}', ')', '{', '5', '}']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    let s = seq!['(', 'a', '{', '2', '}', ')', '{', '5', '}'];
    let f0 = frame0();
    let e = Seq::<Frame>::empty();
    let pushed = e.push(opened(f0));
    lemma_scan_step(s, 0, f0, e, 1, f0, pushed);
    lemma_scan_step(s, 1, f0, pushed, 2, atomed(f0), pushed);
    let f2 = Frame { last: 2, widest: 2, repeated: true, from: 2, ..atomed(f0) };
    assert(bounds_at(s, 3) == Some((2nat, Some(2nat), 5int)));
    assert(f0.last * 2 == 2) by (nonlinear_arith)
        requires
            f0.last == 1,
    ;
    lemma_counted_exact(s, 2, atomed(f0), 2, 5, 2);
    lemma_scan_step(s, 2, atomed(f0), pushed, 5, f2, pushed);
    let f5 = Frame { operand: true, repeated: false, last: 2, widest: 2, ..opened(f0) };
    assert(pushed.last() == opened(f0));
    assert(pushed.drop_last() =~= e);
    lemma_scan_step(s, 5, f2, pushed, 6, f5, e);
    assert(bounds_at(s, 7) == Some((5nat, Some(5nat), 9int)));
    let f6 = Frame { last: 10, widest: 10, repeated: true, from: 6, ..f5 };
    assert(f5.last * 5 == 10) by (nonlinear_arith)
        requires
            f5.last == 2,
    ;
    lemma_counted_exact(s, 6, f5, 5, 9, 10);
    lemma_scan_step(s, 6, f5, e, 9, f6, e);
}

proof fn lemma_scan_example_stray_close()
    ensures
        !balanced(seq!['a', ')']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(scan, 14);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    reveal_with_fuel(class_scan, 5);
    reveal_with_fuel(find_from, 5);
}

proof fn lemma_scan_example_open_group()
    ensures
        !balanced(seq!['(', 'a']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(scan, 14);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    reveal_with_fuel(class_scan, 5);
    reveal_with_fuel(find_from, 5);
}

proof fn lemma_scan_example_open_class()
    ensures
        !balanced(seq!['[', 'a']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(scan, 14);
    reveal_with_fuel(digits_end, 5);
    reveal_with_fuel(num, 5);
    reveal_with_fuel(class_scan, 5);
    reveal_with_fuel(find_from, 5);
}

proof fn lemma_scan_example_balanced_mixed()
    ensures
        balanced(seq!['(', 'a', '|', '[', ']', ']', ')', '\\', ')']),
{
    assert(MAX_REPEAT == 1000);
    reveal_with_fuel(class_scan, 3);
    let s = seq!['(', 'a', '|', '[', ']', ']', ')', '\\', ')'];
    let f0 = frame0();
    let e = Seq::<Frame>::empty();
    let pushed = e.push(opened(f0));
    lemma_scan_step(s, 0, f0, e, 1, f0, pushed);
    lemma_scan_step(s, 1, f0, pushed, 2, atomed(f0), pushed);
    lemma_scan_step(s, 2, atomed(f0), pushed, 3, f0, pushed);
    assert(class_end(s, 3) == 6);
    lemma_scan_step(s, 3, f0, pushed, 6, atomed(f0), pushed);
    assert(pushed.last() == opened(f0));
    assert(pushed.drop_last() =~= e);
    lemma_scan_step(s, 6, atomed(f0), pushed, 7, atomed(f0), e);
    assert(esc_end(s, 7) == 9);
    lemma_scan_step(s, 7, atomed(f0), e, 9, atomed(f0), e);
}

/// The twin steps where the reader did: `scan` from `i` is `scan` from `j`.
proof fn lemma_scan_step(
    chars: Seq<char>,
    i: int,
    cur: Frame,
    stack: Seq<Frame>,
    j: int,
    cur2: Frame,
    stack2: Seq<Frame>,
)
    requires
        0 <= i < chars.len(),
        i < j <= chars.len(),
        step(chars, i, cur, stack) == (Step {
            j,
            cur: cur2,
            stack: stack2,
            big: false,
            stray: false,
        }),
    ensures
        scan(chars, i, cur, stack, false, false) == scan(chars, j, cur2, stack2, false, false),
{
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    /// A host that knows no script.
    struct NoScript;

    impl Scripts for NoScript {
        fn known(&mut self, _chars: &[char], _from: usize, _to: usize) -> bool {
            false
        }
    }

    /// The pattern as `regex` reads it, or RE2's fault.
    fn strict(pattern: &str) -> Result<String, Fault> {
        let chars: Vec<char> = pattern.chars().collect();
        let mut out = String::new();
        read(&chars, &mut NoScript, &mut out).map(|()| out)
    }

    /// RE2's `\123` is an octal character code of up to three digits, `\0` on its own too. `\1`
    /// to `\7` with no octal digit after it is a back-reference, which RE2 does not have, and
    /// `\8` and `\9` are nothing. The same in a class.
    #[test]
    fn an_octal_escape_is_its_character_and_a_back_reference_is_refused() {
        for (pattern, normalised) in [
            (r"\101", "A"),
            (r"\0", r"\x{0}"),
            (r"\012", r"\x{A}"),
            (r"\60", "0"),
            (r"\77", r"\x{3F}"),
            (r"\1011", "A1"),
            (r"\777", r"\x{1FF}"),
            (r"[\101-\132]", "[A-Z]"),
        ] {
            assert_eq!(strict(pattern).as_deref(), Ok(normalised), "{pattern}");
        }
        for c in '1'..='9' {
            for pattern in [
                format!(r"(a)\{c}"),
                format!(r"(a)\{c}8"),
                format!(r"[\{c}]"),
            ] {
                assert_eq!(strict(&pattern), Err(Fault::BadEscape(c)), "{pattern}");
            }
        }
    }

    /// RE2's `\x7F` is two hexadecimal digits and `\x{10FFFF}` any number up to the last code
    /// point, in either case; anything else after `\x` is refused, with the text read so far.
    #[test]
    fn a_hexadecimal_escape_is_its_character() {
        for (pattern, normalised) in [
            (r"\x41", "A"),
            (r"\x{41}", "A"),
            (r"\x{000041}", "A"),
            (r"\x7F", r"\x{7F}"),
            (r"\xaf", r"\x{AF}"),
            (r"\xFA", r"\x{FA}"),
            (r"\x{263a}", r"\x{263A}"),
            (r"\x{10FFFF}", r"\x{10FFFF}"),
            (r"\x411", "A1"),
            (r"[\x41-\x{5a}]", "[A-Z]"),
        ] {
            assert_eq!(strict(pattern).as_deref(), Ok(normalised), "{pattern}");
        }
        for (pattern, to) in [
            (r"\x", 2),
            (r"\x4", 3),
            (r"\x4g", 4),
            (r"\xg1", 3),
            (r"\x{}", 4),
            (r"\x{41", 5),
            (r"\x{4g}", 5),
            (r"\x{110000}", 9),
        ] {
            assert_eq!(
                strict(pattern),
                Err(Fault::BadEscapeSpan(0, to)),
                "{pattern}"
            );
        }
        assert_eq!(hex_value('/'), None);
        assert_eq!(hex_value(':'), None);
        assert_eq!(hex_value('@'), None);
        assert_eq!(hex_value('`'), None);
    }

    /// `{n,m}` is `n` to `m` of the thing before it: `m` may equal `n` or pass it, never be
    /// below it, and neither may pass 1,000, alone or multiplied by the counts nested in it.
    #[test]
    fn a_counted_repetition_goes_up_and_stays_within_a_thousand() {
        for (pattern, normalised) in [
            ("a{2,5}", "a{2,5}"),
            ("a{2,5}?", "a{2,5}?"),
            ("a{0,1}", "a{0,1}"),
            ("a{3,3}", "a{3}"),
            ("a{3}", "a{3}"),
            ("a{3,}", "a{3,}"),
            ("a{1000}", "a{1000}"),
            ("a{0,1000}", "a{0,1000}"),
            ("(a{2,5}){2,200}", "(a{2,5}){2,200}"),
        ] {
            assert_eq!(strict(pattern).as_deref(), Ok(normalised), "{pattern}");
        }
        for (pattern, from, to) in [
            ("a{3,2}", 1, 6),
            ("a{5,2}?", 1, 7),
            ("a{1001}", 1, 7),
            ("a{1001,}", 1, 8),
            ("a{2,1001}", 1, 9),
            ("(a{2,5}){2,201}", 8, 15),
        ] {
            assert_eq!(
                strict(pattern),
                Err(Fault::RepetitionSize(from, to)),
                "{pattern}"
            );
        }
    }

    /// `[[::]]` names no class: the empty name is refused, as `[[:^:]]`'s is.
    #[test]
    fn an_empty_posix_class_name_is_refused() {
        assert_eq!(strict("[[::]]"), Err(Fault::BadClassName(3, 3)));
        assert_eq!(strict("[[:^:]]"), Err(Fault::BadClassName(3, 4)));
        assert_eq!(strict("[[:alpha:]]").as_deref(), Ok("[[:alpha:]]"));
    }

    /// RE2's general categories by name, and nothing else.
    #[test]
    fn a_category_is_one_of_re2_s_names() {
        let chars: Vec<char> = "LuNdXxLuuZ".chars().collect();
        assert!(is_category(&chars, 0, 2));
        assert!(is_category(&chars, 2, 4));
        assert!(is_category(&chars, 0, 1));
        assert!(is_category(&chars, 9, 10));
        assert!(!is_category(&chars, 4, 6));
        assert!(!is_category(&chars, 6, 9));
        assert!(!is_category(&chars, 0, 0));
        assert!(!is_category(&chars, 9, 12));
    }
}
