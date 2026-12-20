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
    concat, done, lemma_piece, lemma_rewrites_empty, no_posix_end_from, renders, rewrites,
    rewritten_by,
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

/// Whether `chars[from..to]` is one of RE2's general categories (`L`, `Lu`, `Nd`, …).
#[verus_verify(external_body)]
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
        extends(old(out)@, final(out)@),
    decreases v,
)]
fn push_dec(out: &mut String, v: u32) {
    if v >= 10 {
        push_dec(out, v / 10);
    }
    proof_decl! { let ghost mid = out@; }
    out.push((48 + (v % 10) as u8) as char);
    proof! {
        assert(out@.take(old(out)@.len() as int) =~= old(out)@) by {
            assert(out@.take(mid.len() as int) =~= mid);
            assert(mid.take(old(out)@.len() as int) =~= old(out)@);
            assert(out@.take(old(out)@.len() as int) =~= out@.take(mid.len() as int).take(
                old(out)@.len() as int,
            ));
        }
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
)]
fn atom(cur: &mut Frame) {
    cur.operand = true;
    cur.repeated = false;
    cur.last = 1;
}

/// The raw character at `i`, written as it is.
#[verus_spec(
    requires
        i < chars@.len(),
        done(None, chars@, i as int, old(out)@),
    ensures
        done(None, chars@, i as int + 1, final(out)@),
)]
fn push_raw(chars: &[char], i: usize, out: &mut String) {
    proof_decl! { let ghost before = out@; }
    out.push(chars[i]);
    proof! {
        assert(out@ =~= before + chars@.subrange(i as int, i + 1));
        lemma_piece(None, chars@, i as int, i + 1, before, chars@.subrange(i as int, i + 1));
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
        r matches Some(found) ==> from < found.1 <= chars@.len() && found.0 < 1_000_000_000,
)]
fn integer(chars: &[char], from: usize) -> Option<(u32, usize)> {
    let len = chars.len();
    let mut at = from;
    let mut v: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= len == chars@.len(),
            v < 1_000_000_000,
        decreases len - at,
    ))]
    while at < len && chars[at].is_ascii_digit() {
        if v < 100_000_000 {
            v = v * 10 + (chars[at] as u32 - '0' as u32);
        }
        at += 1;
    }
    let digits = at - from;
    if digits == 0 || digits > 9 || (digits > 1 && chars[from] == '0') {
        return None;
    }
    Some((v, at))
}

/// The bounds of a repetition whose digits start at `from`, and where it ends, when it is one:
/// RE2's `MaybeParseRepeat`.
#[verus_spec(r =>
    requires
        from <= chars@.len(),
    ensures
        r matches Some(found) ==> from + 2 <= found.2 <= chars@.len() && found.0 < 1_000_000_000
            && (found.1 matches Some(h) ==> h < 1_000_000_000) && chars@[found.2 - 1] == '}',
)]
fn bounds(chars: &[char], from: usize) -> Option<(u32, Option<u32>, usize)> {
    let len = chars.len();
    let (low, mut at) = integer(chars, from)?;
    let high = if at < len && chars[at] == '}' {
        Some(low)
    } else if at < len && chars[at] == ',' {
        at += 1;
        if at < len && chars[at] == '}' {
            None
        } else {
            let (high, next) = integer(chars, at)?;
            at = next;
            Some(high)
        }
    } else {
        return None;
    };
    if at < len && chars[at] == '}' {
        Some((low, high, at + 1))
    } else {
        None
    }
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
        r matches Some(d) ==> d < 16,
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
/// U+10FFFF. The index after it, and the character.
#[verus_spec(r =>
    requires
        i + 1 < chars@.len(),
        chars@[i as int] == '\\',
        chars@[i + 1] == 'x',
    ensures
        r matches Ok(found) ==> i + 4 <= found.0 <= chars@.len(),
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
#[verus_spec(
    requires
        from <= to <= chars@.len(),
)]
fn shaped(chars: &[char], from: usize, to: usize) -> bool {
    let sign_writing = ['S', 'i', 'g', 'n', 'W', 'r', 'i', 't', 'i', 'n', 'g'];
    if to - from == 11 {
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= 11,
                from + 11 == to,
                to <= chars@.len(),
            decreases 11 - k,
        ))]
        while k < 11 {
            if chars[from + k] != sign_writing[k] {
                break;
            }
            k += 1;
        }
        if k == 11 {
            return true;
        }
    }
    // At the start of a word: the next letter is a capital.
    let mut start = true;
    let mut at = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= at <= to <= chars@.len(),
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
    !start
}

/// Whether `chars[from..to]` is one of RE2's: `Any`, a general category or a script.
#[verus_spec(
    requires
        from <= to <= chars@.len(),
)]
fn known_property<S: Scripts>(chars: &[char], from: usize, to: usize, scripts: &mut S) -> bool {
    if to - from == 3 && chars[from] == 'A' && chars[from + 1] == 'n' && chars[from + 2] == 'y' {
        return true;
    }
    if is_category(chars, from, to) {
        return true;
    }
    // A script: a name the host knows as one. `regex` matches names loosely (`IsLatin`,
    // `latin`, `OldItalic`), RE2 exactly.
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
        r matches Ok(j) ==> i + 2 < j <= chars@.len() && done(None, chars@, j as int, final(out)@),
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
    if chars[at] == '{' {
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
        assert(chars@.subrange(i as int, at as int)[0] == '\\');
        assert(chars@.subrange(i as int, at as int)[1] == chars@[i + 1]);
        assert(syntax_piece(chars@.subrange(i as int, at as int)));
        let o = seq!['\\', pc, '{'] + chars@.subrange(from as int, to as int) + seq!['}'];
        assert(out@ =~= before + o);
        lemma_piece(None, chars@, i as int, at as int, before, o);
    }
    Ok(at)
}

/// The escape that starts with the `\` at `i`: the index after it and what it is. A class, a
/// property, an assertion and `\C` are written here, and a character is left to the caller.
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
)]
fn push_flag(v: &mut Vec<char>, c: char) {
    proof_decl! { let ghost was = v@; }
    v.push(c);
    proof! {
        assert forall|m: int| 0 <= m < v@.len() implies flag_char(v@[m]) by {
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
            assert forall|m: int| 0 <= m < pending@.len() implies flag_char(pending@[m]) by {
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
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@),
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
        return Err(Fault::NoArgument(i, i + 1));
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
            assert(syntax_piece(piece));
            assert(out@ =~= before + seq![op, '?']);
            lemma_piece(None, chars@, i as int, i as int + 2, before, seq![op, '?']);
        } else {
            assert(out@ =~= before + chars@.subrange(i as int, i as int + 1));
            lemma_piece(None, chars@, i as int, i as int + 1, before, chars@.subrange(i as int, i as int + 1));
        }
    }
    Ok(at)
}

/// Writes `{low}`, `{low,}` or `{low,high}`, and a lazy `?`.
#[verus_spec(
    ensures
        extends(old(out)@, final(out)@),
)]
fn put_count(out: &mut String, low: u32, high: Option<u32>, lazy: bool) {
    proof_decl! { let ghost b0 = out@; }
    out.push('{');
    proof! { lemma_ext_refl(b0); lemma_ext_push(b0, b0, '{'); }
    proof_decl! { let ghost b1 = out@; }
    push_dec(out, low);
    proof! { lemma_ext_trans(b0, b1, out@); }
    proof_decl! { let ghost b2 = out@; }
    proof! { lemma_ext_refl(b2); }
    if let Some(h) = high {
        if h != low {
            out.push(',');
            proof! { lemma_ext_refl(b2); lemma_ext_push(b2, b2, ','); }
            proof_decl! { let ghost b3 = out@; }
            push_dec(out, h);
            proof! { lemma_ext_trans(b2, b3, out@); }
        }
    } else {
        out.push(',');
        proof! { lemma_ext_refl(b2); lemma_ext_push(b2, b2, ','); }
    }
    proof! { lemma_ext_trans(b0, b2, out@); }
    proof_decl! { let ghost b4 = out@; }
    out.push('}');
    proof! { lemma_ext_refl(b4); lemma_ext_push(b4, b4, '}'); lemma_ext_trans(b0, b4, out@); }
    if lazy {
        proof_decl! { let ghost b5 = out@; }
        out.push('?');
        proof! { lemma_ext_refl(b5); lemma_ext_push(b5, b5, '?'); lemma_ext_trans(b0, b5, out@); }
    }
}

/// The `{` at `i`: a repetition `{n}`, `{n,}` or `{n,m}` of the group's last item, or a
/// literal. The index after it.
#[verus_spec(r =>
    requires
        i < chars@.len(),
        chars@[i as int] == '{',
        done(None, chars@, i as int, old(out)@),
        frame_ok(*old(cur)),
        flag_text(old(pending)@),
        old(pending)@.len() == 0 || i > 0,
    ensures
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@),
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
        assert(piece[0] == '{');
        assert(piece.len() >= 3) by {
            assert(at >= i + 3);
        }
        assert(piece.last() == chars@[at as int - 1]);
        assert(syntax_piece(piece));
        lemma_piece_syntax(chars@, i as int, at as int, before, out@);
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
        r matches Ok(j) ==> i + 2 < j <= chars@.len() && done(None, chars@, j as int, final(out)@),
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
            flag_text(pending@),
            pending@.len() == 0 || i > 0,
            done(None, chars@, i as int, out@),
        decreases len - at,
    ))]
    while at < len {
        let c = chars[at];
        at += 1;
        if c == 'i' || c == 'm' || c == 's' || c == 'U' {
            saw = true;
            if negated {
                push_flag(&mut off, c);
            } else {
                push_flag(&mut on, c);
            }
        } else if c == '-' && !negated {
            negated = true;
            saw = false;
        } else if c == ':' || c == ')' {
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
                    assert(piece[0] == chars@[i as int] && piece[1] == chars@[i as int + 1]);
                    assert(piece.len() >= 3);
                    assert(syntax_piece(piece));
                    let dash = if off@.len() > 0 { seq!['-'] + off@ } else { Seq::empty() };
                    let o = seq!['(', '?'] + on@ + dash + seq![':'];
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
                assert(piece[0] == chars@[i as int] && piece[1] == chars@[i as int + 1]);
                assert(piece.len() >= 3);
                assert(syntax_piece(piece));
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
        r matches Ok(j) ==> i < j <= chars@.len() && done(None, chars@, j as int, final(out)@),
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
        assert(piece.len() >= 3);
        assert(syntax_piece(piece));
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
            && (*final(gone) ==> no_posix_end_from(chars@, j as int + 2)),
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
        decreases len - at,
    ))]
    while at < len {
        let q = at;
        let c = chars[q];
        at += 1;
        if c == ']' && !first {
            push_raw(chars, q, out);
            return Ok(at);
        }
        first = false;
        if c == '[' && at < len && chars[at] == ':' {
            // A POSIX class `[:alpha:]`.
            let found = if *gone {
                None
            } else {
                find_posix_end(chars, at + 1)
            };
            if let Some(end) = found {
                let from = if end > at + 1 && chars[at + 1] == '^' {
                    at + 2
                } else {
                    at + 1
                };
                if !is_posix_class(chars, from, end) {
                    return Err(Fault::BadClassName(at + 1, end));
                }
                proof_decl! { let ghost before = out@; }
                push_chars(out, chars, q, end + 2);
                proof! {
                    let piece = chars@.subrange(q as int, end as int + 2);
                    assert(piece[0] == '[' && piece[1] == ':');
                    assert(piece.last() == chars@[end as int + 1]);
                    assert(syntax_piece(piece));
                    lemma_piece(None, chars@, q as int, end as int + 2, before, piece);
                }
                at = end + 2;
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
/// `lit_code` of it, and what is syntax is written as `regex` reads it. Every group it opens it
/// closes: an unclosed group is `Fault::MissingClose`, an unclosed class `Fault::MissingBracket`.
#[verus_spec(r =>
    requires
        old(out)@.len() == 0,
    ensures
        r is Ok ==> rewrites(None, chars@, final(out)@),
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
        decreases len - i,
    ))]
    while i < len {
        let c = chars[i];
        if !(c == '*' || c == '+' || c == '?' || c == '{' || c == '(') {
            flush(chars, i, &mut pending, out);
        }
        if c == '(' {
            i = open(chars, i, &mut cur, &mut stack, &mut pending, out)?;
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
        } else if c == '|' {
            push_raw(chars, i, out);
            cur.operand = false;
            cur.repeated = false;
            cur.last = 1;
            i += 1;
        } else if c == '*' || c == '+' || c == '?' {
            i = repeat(chars, i, &mut cur, out)?;
        } else if c == '{' {
            i = counted(chars, i, &mut cur, &mut pending, out)?;
        } else if c == '.' || c == '^' || c == '$' {
            push_raw(chars, i, out);
            atom(&mut cur);
            i += 1;
        } else if c == '[' {
            i = class(chars, i, scripts, &mut gone, out)?;
            atom(&mut cur);
        } else if c == '\\' {
            if i + 1 < len && chars[i + 1] == 'Q' {
                i = quoted(chars, i, &mut cur, out);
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
            }
        } else {
            push_lit_at(chars, i, c, out);
            atom(&mut cur);
            i += 1;
        }
    }
    if !stack.is_empty() {
        return Err(Fault::MissingClose(0));
    }
    flush(chars, len, &mut pending, out);
    proof! { assert(chars@.take(len as int) =~= chars@); }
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
)]
fn quoted(chars: &[char], i: usize, cur: &mut Frame, out: &mut String) -> usize {
    let len = chars.len();
    proof! {
        assert(chars@.subrange(i as int, i + 2) =~= seq!['\\', 'Q']);
        lemma_piece(None, chars@, i as int, i + 2, out@, Seq::empty());
        assert(out@ + Seq::<char>::empty() =~= out@);
    }
    let mut at = i + 2;
    let mut any = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 2 <= at <= len == chars@.len(),
            done(None, chars@, at as int, out@),
            frame_ok(*cur),
        decreases len - at,
    ))]
    while at < len {
        if chars[at] == '\\' && at + 1 < len && chars[at + 1] == 'E' {
            proof! {
                assert(chars@.subrange(at as int, at + 2) =~= seq!['\\', 'E']);
                lemma_piece(None, chars@, at as int, at + 2, out@, Seq::empty());
                assert(out@ + Seq::<char>::empty() =~= out@);
            }
            at += 2;
            break;
        }
        push_lit_at(chars, at, chars[at], out);
        atom(cur);
        any = true;
        at += 1;
    }
    if !any {
        cur.repeated = false;
    }
    at
}

verus! {

/// The names RE2 knows beyond its categories: the host (Sigma's `regex`) says whether a
/// `\p{Name}` of the shape of a script is one it knows.
pub trait Scripts {
    /// Whether `chars[from..to]` names a script.
    fn known(&mut self, chars: &[char], from: usize, to: usize) -> (r: bool);
}

#[cfg(verus_keep_ghost)]
use super::{hex, is_octal, is_octal_escape, octal};

/// `b` is `a` and more.
pub open spec fn extends(a: Seq<char>, b: Seq<char>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

/// `a` is `a` and nothing more.
proof fn lemma_ext_refl(a: Seq<char>)
    ensures
        extends(a, a),
{
    assert(a.take(a.len() as int) =~= a);
}

/// `b` and one more character is still `a` and more.
proof fn lemma_ext_push(a: Seq<char>, b: Seq<char>, c: char)
    requires
        extends(a, b),
    ensures
        extends(a, b.push(c)),
{
    assert(b.push(c).take(a.len() as int) =~= b.take(a.len() as int));
}

/// `a` and more, and more.
proof fn lemma_ext_trans(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
    assert(c.take(b.len() as int).take(a.len() as int) =~= c.take(a.len() as int));
}

/// A frame whose products are within RE2's bound.
closed spec fn frame_ok(f: Frame) -> bool {
    f.last <= MAX_REPEAT && f.widest <= MAX_REPEAT
}

/// Every frame on the stack is within the bound.
closed spec fn stack_ok(s: Seq<Frame>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> frame_ok(#[trigger] s[k])
}


/// What the rewrite writes for a piece of the pattern: the piece as written; a literal after
/// a backslash (`{` as `\{`, a `\Q` run's metacharacter) or as its code point (`]` as
/// `\x{5D}`); an escaped character as its code point (`\.` as `\x{2E}`), or as the character
/// (`\/` as `/`); an octal escape as the code point it names (`\012` as `\x{A}`); nothing for
/// the `\Q` and `\E` that quote the characters between them; the any-byte `\C` as `.`; and
/// `(?P<n_` for the opening `(?<` or `(?P<` of a named group, whose name the `regex` crate
/// wants to start with a letter.
pub open spec fn renders_strict(piece: Seq<char>, out: Seq<char>) -> bool {
    ||| syntax_piece(piece)
    ||| piece.len() == 1 && out == lit_code(piece[0] as u32 as nat)
    ||| exists|code: nat| #[trigger] lit_escape(piece, code) && out == lit_code(code)
    ||| out == piece
    ||| piece.len() == 1 && out == seq!['\\', piece[0]]
    ||| piece.len() == 1 && out == hex(true, piece[0] as u32 as nat)
    ||| piece.len() == 1 && out == hex(false, piece[0] as u32 as nat)
    ||| piece.len() == 2 && piece[0] == '\\' && out == hex(true, piece[1] as u32 as nat)
    ||| piece.len() == 2 && piece[0] == '\\' && out == hex(false, piece[1] as u32 as nat)
    ||| piece == seq!['\\', '/'] && out == seq!['/']
    ||| piece == seq!['\\', 'C'] && out == seq!['.']
    ||| is_octal_escape(piece) && out == hex(true, octal(piece.drop_first()))
    ||| is_octal_escape(piece) && out == hex(false, octal(piece.drop_first()))
    ||| (piece == seq!['\\', 'Q'] || piece == seq!['\\', 'E']) && out.len() == 0
    ||| (piece == seq!['(', '?', '<'] || piece == seq!['(', '?', 'P', '<']) && out == seq![
        '(',
        '?',
        'P',
        '<',
        'n',
        '_',
    ]
}

/// The characters of the groups `(?i)`, `(?-s)`: text the strict reader writes late.
pub open spec fn flag_text(s: Seq<char>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> flag_char(s[k])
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
/// that is no letter or digit, a control escape (`\n`), an octal escape, or `\x41`, `\x{263A}`
/// (whose value is held by the differential tests, not by the proof).
pub open spec fn lit_escape(piece: Seq<char>, code: nat) -> bool {
    ||| piece.len() == 2 && piece[0] == '\\' && code == piece[1] as u32 as nat
        && (piece[1] as u32) < 128 && !is_alnum(piece[1])
    ||| piece.len() == 2 && piece[0] == '\\' && ctrl_escape_char(piece[1])
    ||| is_octal_escape(piece) && code == octal(piece.drop_first())
    ||| piece.len() >= 4 && piece[0] == '\\' && piece[1] == 'x'
}

/// A character of a flag group.
pub open spec fn flag_char(c: char) -> bool {
    matches!(c, '(' | '?' | ')' | 'i' | 'm' | 's' | 'U' | '-')
}

/// The letter of a control escape.
pub open spec fn ctrl_escape_char(c: char) -> bool {
    matches!(c, 'a' | 'f' | 'n' | 'r' | 't' | 'v')
}

/// The letter after a backslash that makes a class or an assertion.
pub open spec fn class_escape_char(c: char) -> bool {
    matches!(c, 'd' | 'D' | 's' | 'S' | 'w' | 'W' | 'p' | 'P' | 'A' | 'z' | 'b' | 'B' | 'C')
}

/// A repetition operator.
pub open spec fn rep_op_char(c: char) -> bool {
    matches!(c, '*' | '+' | '?')
}

/// An ASCII letter or digit.
pub open spec fn is_alnum(c: char) -> bool {
    ('0' <= c && c <= '9') || ('A' <= c && c <= 'Z') || ('a' <= c && c <= 'z')
}

/// A piece of syntax, whose normalised form is no literal: an escape class (`\d`, `\pL`,
/// `\p{Greek}`, `\b`, `\C`), a group's opening (`(?:`, `(?P<name>`) or flags (`(?i)`), a
/// counted repetition (`{2,3}`), a POSIX class (`[:alpha:]`), a lazy operator (`*?`).
pub open spec fn syntax_piece(p: Seq<char>) -> bool {
    ||| p.len() >= 2 && p[0] == '\\' && class_escape_char(p[1])
    ||| p.len() >= 3 && p[0] == '(' && p[1] == '?'
    ||| p.len() >= 3 && p[0] == '{' && (p.last() == '}' || p.last() == '?')
    ||| p.len() >= 4 && p[0] == '[' && p[1] == ':' && p.last() == ']'
    ||| p.len() == 2 && rep_op_char(p[0]) && p[1] == '?'
}


/// The output grew, and the piece is syntax: whatever it grew by renders it.
proof fn lemma_piece_syntax(chars: Seq<char>, i: int, j: int, before: Seq<char>, after: Seq<char>)
    requires
        0 <= i <= j <= chars.len(),
        rewrites(None, chars.take(i), before),
        syntax_piece(chars.subrange(i, j)),
        before.len() <= after.len(),
        after.take(before.len() as int) == before,
    ensures
        rewrites(None, chars.take(j), after),
{
    assert(after =~= before + after.skip(before.len() as int));
    lemma_piece(None, chars, i, j, before, after.skip(before.len() as int));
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
        let (ps, os) = choose|ps: Seq<Seq<char>>, os: Seq<Seq<char>>|
            #[trigger] rewritten_by(None, ps, os, chars.take(i), out);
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
                        p0.add(post)[m],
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

} // verus!
