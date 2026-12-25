//! The scanners of the grammar ([`crate::parser`]): where a word or a string
//! ends, read where the grammar expects one. Offsets are bytes and always on
//! a char boundary (`boundary`); each scanner is proved to read what the
//! grammar's specification (`crate::grammar`) says of the characters there.

#[cfg(verus_keep_ghost)]
use crate::grammar;
#[cfg(verus_keep_ghost)]
use opentide_spec::{
    char_boundary, char_utf8_len, chars_within, lemma_ascii_byte, lemma_boundary_ends,
    lemma_byte_in_char, lemma_chars_within, lemma_encode_scalar, lemma_encode_utf8_len,
    lemma_encode_utf8_take, lemma_lead_byte, lemma_prefix_boundary, lemma_prefix_strict, utf8_len,
};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::utf8::{
    encode_scalar, encode_utf8, encode_utf8_concat, encode_utf8_decode_utf8,
    encode_utf8_valid_utf8, is_ascii_chars, is_ascii_chars_encode_utf8, is_char_boundary,
    is_char_boundary_iff_not_is_continuation_byte, is_char_boundary_start_end_of_seq,
};

verus! {

/// The classes of characters a run is made of: `grammar::within`.
#[derive(Clone, Copy)]
pub enum Class {
    Blank,
    /// A bare word: anything but blanks and `()[]{},"'|=<>!`.
    Bare,
    /// An unquoted range bound.
    Bound,
    /// A part of a field's name, after its first character.
    Field,
    /// A name with no `-`.
    Name,
    Digit,
    /// A network's address.
    Address,
    /// What an aggregation passes over.
    Skipped,
}

/// Whether `pos` is a char boundary of `t`, inside it or at its end.
pub open spec fn boundary(t: Seq<char>, pos: usize) -> bool {
    char_boundary(t, pos as nat) && pos <= utf8_len(t)
}

/// The character at byte `pos`, counted from the start of `t`.
pub open spec fn at(t: Seq<char>, pos: usize) -> int {
    chars_within(t, pos as nat) as int
}

/// One boundary a character.
pub proof fn lemma_at(t: Seq<char>, a: usize, b: usize)
    requires
        boundary(t, a),
        boundary(t, b),
    ensures
        0 <= at(t, a) <= t.len(),
        a < b <==> at(t, a) < at(t, b),
        a == b <==> at(t, a) == at(t, b),
        a == utf8_len(t) <==> at(t, a) == t.len(),
{
    lemma_chars_within(t, a as nat);
    lemma_chars_within(t, b as nat);
    if at(t, a) < at(t, b) {
        lemma_prefix_strict(t, at(t, a), at(t, b));
    }
    if at(t, b) < at(t, a) {
        lemma_prefix_strict(t, at(t, b), at(t, a));
    }
    lemma_boundary_ends(t);
    if at(t, a) < t.len() {
        lemma_prefix_strict(t, at(t, a), t.len() as int);
    }
    assert(t.take(t.len() as int) =~= t);
}

/// The boundary after the character at `pos`, and the text from `pos`.
proof fn lemma_step(t: Seq<char>, pos: usize)
    requires
        boundary(t, pos),
        at(t, pos) < t.len(),
    ensures
        encode_utf8(t).len() == utf8_len(t),
        pos + char_utf8_len(t[at(t, pos)]) <= utf8_len(t),
        chars_within(t, pos as nat + char_utf8_len(t[at(t, pos)])) == at(t, pos) + 1,
        char_boundary(t, pos as nat + char_utf8_len(t[at(t, pos)])),
        char_utf8_len(t[at(t, pos)]) == encode_scalar(t[at(t, pos)] as u32).len(),
        encode_utf8(t)[pos as int] < 0x80 <==> t[at(t, pos)] < '\u{80}',
        encode_utf8(t)[pos as int] < 0x80 ==> t[at(t, pos)] as u32 == encode_utf8(t)[pos as int],
        is_char_boundary(encode_utf8(t), pos as int),
        encode_utf8(t.skip(at(t, pos))) == encode_utf8(t).skip(pos as int),
{
    let k = at(t, pos);
    let c = t[k];
    lemma_lead_byte(t, k);
    lemma_encode_utf8_take(t, k);
    lemma_encode_scalar(c);
    lemma_prefix_boundary(t, k + 1);
    assert(encode_utf8(t)[pos as int + 0] == encode_scalar(c as u32)[0]);
    encode_utf8_valid_utf8(t);
    is_char_boundary_iff_not_is_continuation_byte(encode_utf8(t), pos as int);
    if encode_utf8(t)[pos as int] < 0x80 {
        lemma_ascii_byte(t, pos as int);
    }
    assert(t =~= t.take(k) + t.skip(k));
    encode_utf8_concat(t.take(k), t.skip(k));
    lemma_encode_utf8_len(t.take(k));
    assert(encode_utf8(t.skip(k)) =~= encode_utf8(t).skip(pos as int));
}

/// The words of the grammar, which are ASCII.
pub proof fn lemma_words()
    ensures
        is_ascii_chars("and"@) && "and"@.len() == 3,
        is_ascii_chars("or"@) && "or"@.len() == 2,
        is_ascii_chars("not"@) && "not"@.len() == 3,
        is_ascii_chars("to"@) && "to"@.len() == 2,
        is_ascii_chars("in"@) && "in"@.len() == 2,
        is_ascii_chars("select"@) && "select"@.len() == 6,
        is_ascii_chars("distinct"@) && "distinct"@.len() == 8,
        is_ascii_chars("from"@) && "from"@.len() == 4,
        is_ascii_chars("where"@) && "where"@.len() == 5,
        is_ascii_chars("as"@) && "as"@.len() == 2,
        is_ascii_chars("group-by"@) && "group-by"@.len() == 8,
        is_ascii_chars("order-by"@) && "order-by"@.len() == 8,
        is_ascii_chars("asc"@) && "asc"@.len() == 3,
        is_ascii_chars("desc"@) && "desc"@.len() == 4,
        is_ascii_chars("limit"@) && "limit"@.len() == 5,
        is_ascii_chars("foreach"@) && "foreach"@.len() == 7,
        is_ascii_chars("rgx_extract"@) && "rgx_extract"@.len() == 11,
{
    reveal_strlit("and");
    reveal_strlit("or");
    reveal_strlit("not");
    reveal_strlit("to");
    reveal_strlit("in");
    reveal_strlit("select");
    reveal_strlit("distinct");
    reveal_strlit("from");
    reveal_strlit("where");
    reveal_strlit("as");
    reveal_strlit("group-by");
    reveal_strlit("order-by");
    reveal_strlit("asc");
    reveal_strlit("desc");
    reveal_strlit("limit");
    reveal_strlit("foreach");
    reveal_strlit("rgx_extract");
}

} // verus!

/// The text's length in bytes.
#[verus_spec(r => ensures r == utf8_len(text@), boundary(text@, r), at(text@, r) == text@.len())]
#[expect(
    clippy::needless_as_bytes,
    reason = "Verus knows the length of a str for ASCII alone"
)]
pub(crate) fn text_len(text: &str) -> usize {
    proof! {
        lemma_encode_utf8_len(text@);
        lemma_boundary_ends(text@);
    }
    text.as_bytes().len()
}

/// The character at `pos` and the boundary after it.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r is None <==> at(text@, pos) == text@.len(),
        r matches Some((c, next)) ==> at(text@, pos) < text@.len() && c == text@[at(text@, pos)]
            && boundary(text@, next) && at(text@, next) == at(text@, pos) + 1 && pos < next,
)]
pub(crate) fn next_char(text: &str, pos: usize) -> Option<(char, usize)> {
    let bytes = text.as_bytes();
    proof! {
        lemma_encode_utf8_len(text@);
        lemma_at(text@, pos, pos);
        if at(text@, pos) < text@.len() {
            lemma_step(text@, pos);
        }
    }
    if pos >= bytes.len() {
        return None;
    }
    let first = bytes[pos];
    if first < 0x80 {
        return Some((first as char, pos + 1));
    }
    let (_, rest) = text.split_at(pos);
    proof! {
        let k = at(text@, pos);
        assert(rest.spec_bytes() =~= encode_utf8(text@.skip(k)));
        encode_utf8_decode_utf8(rest@);
        encode_utf8_decode_utf8(text@.skip(k));
        assert(rest@ == text@.skip(k));
    }
    let c = rest.chars().next()?;
    Some((c, pos + c.len_utf8()))
}

/// `char::is_alphanumeric` of a character past ASCII.
#[verus_verify(external_body)]
#[verus_spec(r => ensures r == grammar::wide_alphanumeric(c))]
fn wide_alphanumeric(c: char) -> bool {
    c.is_alphanumeric()
}

#[verus_spec(r => ensures r == grammar::letter(c))]
fn letter(c: char) -> bool {
    c.is_ascii_alphabetic()
}

#[verus_spec(r => ensures r == grammar::digit(c))]
fn digit(c: char) -> bool {
    c.is_ascii_digit()
}

/// Whether `c` after a word makes it part of a longer one: `from-host`,
/// `and.x` and `groups` hold no keyword (exabeam-1.0, "Whole word").
#[verus_spec(r => ensures r == grammar::runs_on(c))]
fn runs_on(c: char) -> bool {
    if c < '\u{80}' {
        letter(c) || digit(c) || c == '_' || c == '.' || c == '-'
    } else {
        wide_alphanumeric(c)
    }
}

/// Whether a run of `class` holds `c`.
#[verus_spec(r => ensures r == grammar::within(class, c))]
fn within(class: Class, c: char) -> bool {
    match class {
        Class::Blank => c.is_whitespace(),
        Class::Bare => {
            !(c == '('
                || c == ')'
                || c == '['
                || c == ']'
                || c == '{'
                || c == '}'
                || c == ','
                || c == '"'
                || c == '\''
                || c == '|'
                || c == '='
                || c == '<'
                || c == '>'
                || c == '!'
                || c.is_whitespace())
        }
        Class::Bound => c != ']' && c != '}' && !c.is_whitespace(),
        Class::Field => letter(c) || digit(c) || c == '_' || c == '-',
        Class::Name => letter(c) || digit(c) || c == '_',
        Class::Digit => digit(c),
        Class::Address => digit(c) || matches!(c, 'a'..='f' | 'A'..='F' | ':' | '.'),
        Class::Skipped => c != ')',
    }
}

/// The end of the run of `class` at `pos`.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        boundary(text@, r),
        at(text@, r) == grammar::run(text@, at(text@, pos), class),
        pos <= r,
)]
pub(crate) fn run(text: &str, pos: usize, class: Class) -> usize {
    let mut end = pos;
    proof! { lemma_at(text@, pos, pos); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, end),
            pos <= end,
            0 <= at(text@, end) <= text@.len(),
            grammar::run(text@, at(text@, end), class) == grammar::run(text@, at(text@, pos), class),
        ensures
            boundary(text@, end),
            pos <= end,
            at(text@, end) == grammar::run(text@, at(text@, pos), class),
        decreases text@.len() - at(text@, end),
    ))]
    loop {
        match next_char(text, end) {
            Some((c, next)) if within(class, c) => end = next,
            _ => break,
        }
    }
    end
}

/// Whether the character at `pos` is `c`.
#[verus_spec(r => requires boundary(text@, pos), ensures r == grammar::on(text@, at(text@, pos), c))]
pub(crate) fn on(text: &str, pos: usize, c: char) -> bool {
    match next_char(text, pos) {
        Some((found, _)) => found == c,
        None => false,
    }
}

/// The end of the name at `pos`, a letter or `_` then letters, digits and `_`;
/// `None` when there is none, or it runs on into a word.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r matches Some(e) ==> boundary(text@, e) && pos < e,
        grammar::alias(text@, at(text@, pos)) == match r {
            Some(e) => Some(grammar::after(text@, at(text@, e))),
            None => None,
        },
)]
pub(crate) fn name_end(text: &str, pos: usize) -> Option<usize> {
    proof! { reveal(grammar::alias); }
    let (first, next) = next_char(text, pos)?;
    if !(letter(first) || first == '_') {
        return None;
    }
    let end = run(text, next, Class::Name);
    match next_char(text, end) {
        Some((c, _)) if runs_on(c) => None,
        _ => Some(end),
    }
}

/// Whether `pos..end` holds zeros alone.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
        pos <= end,
    ensures
        r == !exists|k: int| at(text@, pos) <= k < at(text@, end) && #[trigger] text@[k] != '0',
)]
pub(crate) fn zeros(text: &str, pos: usize, end: usize) -> bool {
    let mut i = pos;
    proof! {
        lemma_at(text@, pos, end);
        lemma_at(text@, end, end);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, i),
            boundary(text@, end),
            pos <= i <= end,
            0 <= at(text@, pos) <= at(text@, i) <= at(text@, end) <= text@.len(),
            forall|k: int| at(text@, pos) <= k < at(text@, i) ==> #[trigger] text@[k] == '0',
        decreases text@.len() - at(text@, i),
    ))]
    while i < end {
        proof! { lemma_at(text@, i, end); }
        match next_char(text, i) {
            Some(('0', next)) => {
                proof! { lemma_at(text@, next, end); }
                i = next;
            }
            _ => return false,
        }
    }
    true
}

/// The end of the string at `pos`: past its closing quote. `None` when it
/// never closes, or a NUL comes first, as the lexer reads one
/// (`crate::lexer`'s `DOUBLE` and `SINGLE`).
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r matches Some(e) ==> boundary(text@, e) && pos < e && grammar::quote(text@, at(text@, e) - 1),
        grammar::string_end(text@, at(text@, pos)) == match r {
            Some(e) => Some(at(text@, e)),
            None => None,
        },
)]
pub(crate) fn string_end(text: &str, pos: usize) -> Option<usize> {
    let (quote, body) = next_char(text, pos)?;
    if quote != '"' && quote != '\'' {
        return None;
    }
    let mut i = body;
    proof! { lemma_at(text@, body, body); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, i),
            pos < i,
            0 <= at(text@, i) <= text@.len(),
            quote == '"' || quote == '\'',
            grammar::string_end(text@, at(text@, pos)) == grammar::closing(text@, at(text@, i), quote),
        decreases text@.len() - at(text@, i),
    ))]
    loop {
        proof! { reveal_with_fuel(grammar::closing, 3); }
        let (c, next) = next_char(text, i)?;
        if c == '\0' {
            return None;
        }
        if c == quote {
            return Some(next);
        }
        i = next;
        if c == '\\' {
            let (escaped, next) = next_char(text, i)?;
            if escaped == '\0' {
                return None;
            }
            i = next;
        }
    }
}

/// The end of the field's name at `pos`: `[A-Za-z_][A-Za-z0-9_-]*`, with `.`
/// between parts.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r matches Some(e) ==> boundary(text@, e) && pos < e,
        grammar::field_end(text@, at(text@, pos)) == match r {
            Some(e) => Some(at(text@, e)),
            None => None,
        },
)]
pub(crate) fn field_end(text: &str, pos: usize) -> Option<usize> {
    let (first, next) = next_char(text, pos)?;
    if !(letter(first) || first == '_') {
        return None;
    }
    let mut end = run(text, next, Class::Field);
    proof_decl! { let ghost mut from = at(text@, pos); }
    proof! {
        lemma_at(text@, next, end);
        lemma_at(text@, end, end);
        reveal_with_fuel(grammar::field_end, 2);
    }
    #[expect(
        clippy::while_let_loop,
        reason = "Verus gives the reason of the exit to a `break` alone"
    )]
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, end),
            pos < end,
            0 <= from < at(text@, end) <= text@.len(),
            grammar::name_start(text@, from),
            at(text@, end) == grammar::run(text@, from + 1, Class::Field),
            grammar::field_end(text@, at(text@, pos)) == grammar::field_end(text@, from),
        ensures
            boundary(text@, end),
            pos < end,
            grammar::field_end(text@, at(text@, pos)) == Some(at(text@, end)),
        decreases text@.len() - at(text@, end),
    ))]
    loop {
        proof! { reveal_with_fuel(grammar::field_end, 2); }
        let Some(('.', part)) = next_char(text, end) else {
            break;
        };
        let Some((first, next)) = next_char(text, part) else {
            break;
        };
        if !(letter(first) || first == '_') {
            break;
        }
        end = run(text, next, Class::Field);
        proof! {
            lemma_at(text@, next, end);
            lemma_at(text@, end, end);
            from = at(text@, part);
        }
    }
    Some(end)
}

/// Whether the text from `pos` starts with `word` (in lower case), in any
/// case.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        is_ascii_chars(word@),
    ensures
        r == grammar::starts(text@, at(text@, pos), word@),
        r ==> pos + word@.len() <= usize::MAX && boundary(text@, (pos + word@.len()) as usize)
            && at(text@, (pos + word@.len()) as usize) == at(text@, pos) + word@.len(),
)]
pub(crate) fn starts(text: &str, pos: usize, word: &str) -> bool {
    let (bytes, letters) = (text.as_bytes(), word.as_bytes());
    let (size, mut n): (usize, usize) = (bytes.len(), 0);
    proof! {
        lemma_encode_utf8_len(text@);
        lemma_at(text@, pos, pos);
        is_ascii_chars_encode_utf8(word@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            is_ascii_chars(word@),
            word@.len() == letters@.len(),
            forall|k: int| 0 <= k < word@.len() ==> #[trigger] word@[k] as int == letters@[k] as int,
            boundary(text@, pos),
            bytes@ == encode_utf8(text@),
            bytes@.len() == utf8_len(text@),
            n <= word@.len(),
            size == bytes@.len(),
            pos + n <= size,
            boundary(text@, (pos + n) as usize),
            at(text@, (pos + n) as usize) == at(text@, pos) + n,
            0 <= at(text@, pos),
            at(text@, pos) + n <= text@.len(),
            forall|k: int| 0 <= k < n ==> grammar::lower(#[trigger] text@[at(text@, pos) + k])
                == word@[k] as int,
        decreases word@.len() - n,
    ))]
    while n < letters.len() {
        proof! {
            lemma_at(text@, (pos + n) as usize, (pos + n) as usize);
            if at(text@, pos) + n < text@.len() {
                lemma_step(text@, (pos + n) as usize);
            }
        }
        if n >= size - pos {
            return false;
        }
        let byte = bytes[pos + n];
        proof! {
            // The one character that decides, if `word` is not here.
            assert(grammar::starts(text@, at(text@, pos), word@) ==> grammar::lower(
                text@[at(text@, pos) + n],
            ) == word@[n as int] as int);
        }
        let lower = if matches!(byte, 0x41..=0x5A) {
            byte + 32
        } else {
            byte
        };
        if lower != letters[n] {
            return false;
        }
        proof! {
            let c = text@[at(text@, pos) + n];
            assert(c < '\u{80}');
            assert(char_utf8_len(c) == 1);
            assert((pos + n + 1) as usize == pos + n + 1);
        }
        n += 1;
    }
    proof! { assert(n == word@.len()); }
    true
}

/// Whether `word` is at `pos`, whole.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        is_ascii_chars(word@),
    ensures
        r == grammar::word_at(text@, at(text@, pos), word@),
        r ==> pos + word@.len() <= usize::MAX && boundary(text@, (pos + word@.len()) as usize)
            && at(text@, (pos + word@.len()) as usize) == at(text@, pos) + word@.len(),
)]
pub(crate) fn word_at(text: &str, pos: usize, word: &str) -> bool {
    starts(text, pos, word) && {
        proof! {
            lemma_at(text@, pos, pos);
            is_ascii_chars_encode_utf8(word@);
        }
        !runs_on_at(text, pos + word.len())
    }
}

/// Whether the character at `pos` makes the word before it longer.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == (at(text@, pos) < text@.len() && grammar::runs_on(text@[at(text@, pos)])),
)]
pub(crate) fn runs_on_at(text: &str, pos: usize) -> bool {
    match next_char(text, pos) {
        Some((c, _)) => runs_on(c),
        None => false,
    }
}

/// Whether the text from `pos` to `end` is `word`, in any case.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
        is_ascii_chars(word@),
    ensures
        r == grammar::is(text@, at(text@, pos), at(text@, end), word@),
)]
pub(crate) fn is(text: &str, pos: usize, end: usize, word: &str) -> bool {
    starts(text, pos, word) && {
        proof! {
            is_ascii_chars_encode_utf8(word@);
            lemma_at(text@, end, (pos + word@.len()) as usize);
        }
        end == pos + word.len()
    }
}

/// Whether the text from `pos` to `end` is `AND`, `OR` or `NOT`.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
    ensures
        r == grammar::boolean(text@, at(text@, pos), at(text@, end)),
)]
pub(crate) fn boolean(text: &str, pos: usize, end: usize) -> bool {
    proof! { lemma_words(); }
    is(text, pos, end, "and") || is(text, pos, end, "or") || is(text, pos, end, "not")
}

/// Whether the text from `pos` to `end` is a filter operator.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
    ensures
        r == grammar::operator_word(text@, at(text@, pos), at(text@, end)),
)]
pub(crate) fn operator_word(text: &str, pos: usize, end: usize) -> bool {
    proof! { lemma_words(); }
    boolean(text, pos, end) || is(text, pos, end, "to") || is(text, pos, end, "in")
}

/// Whether the text from `pos` to `end` starts a clause.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
    ensures
        r == grammar::clause_word(text@, at(text@, pos), at(text@, end)),
)]
pub(crate) fn clause_word(text: &str, pos: usize, end: usize) -> bool {
    proof! { lemma_words(); }
    is(text, pos, end, "select")
        || is(text, pos, end, "from")
        || is(text, pos, end, "where")
        || is(text, pos, end, "as")
        || is(text, pos, end, "group-by")
        || is(text, pos, end, "order-by")
        || is(text, pos, end, "limit")
        || is(text, pos, end, "foreach")
}

/// Whether `GROUP-BY` or `ORDER-BY` is at `pos`, whole.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::hyphen_word(text@, at(text@, pos)),
)]
pub(crate) fn hyphen_word(text: &str, pos: usize) -> bool {
    proof! { lemma_words(); }
    word_at(text, pos, "group-by") || word_at(text, pos, "order-by")
}

/// Whether a clause keyword is at `pos`, whole.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::clause_at(text@, at(text@, pos)),
)]
pub(crate) fn clause_at(text: &str, pos: usize) -> bool {
    proof! { lemma_words(); }
    word_at(text, pos, "select")
        || word_at(text, pos, "from")
        || word_at(text, pos, "where")
        || word_at(text, pos, "as")
        || hyphen_word(text, pos)
        || word_at(text, pos, "limit")
        || word_at(text, pos, "foreach")
}

/// Whether the text from `pos` to `end` holds a `-`.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
    ensures
        r == grammar::hyphen(text@, at(text@, pos), at(text@, end)),
)]
pub(crate) fn hyphen(text: &str, pos: usize, end: usize) -> bool {
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, pos),
            boundary(text@, i),
            boundary(text@, end),
            pos <= i,
            forall|k: int| at(text@, pos) <= k < at(text@, i) ==> !grammar::on(text@, k, '-'),
        decreases text@.len() - at(text@, i),
    ))]
    loop {
        proof! {
            lemma_at(text@, i, end);
            lemma_at(text@, pos, i);
        }
        if i >= end {
            return false;
        }
        match next_char(text, i) {
            Some(('-', _)) => {
                proof! { assert(grammar::on(text@, at(text@, i), '-')); }
                return true;
            }
            Some((_, next)) => i = next,
            None => return false,
        }
    }
}

/// Whether the text from `pos` to `end` is a number: `[+-]?\d+(\.\d+)?`.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
        boundary(text@, end),
    ensures
        r == grammar::number(text@, at(text@, pos), at(text@, end)),
)]
pub(crate) fn number(text: &str, pos: usize, end: usize) -> bool {
    let from = match next_char(text, pos) {
        Some(('+' | '-', next)) => next,
        _ => pos,
    };
    let whole = run(text, from, Class::Digit);
    proof! {
        lemma_at(text@, from, whole);
        lemma_at(text@, whole, end);
    }
    if whole == from {
        return false;
    }
    if whole == end {
        return true;
    }
    match next_char(text, whole) {
        Some(('.', part)) => {
            let last = run(text, part, Class::Digit);
            proof! {
                lemma_at(text@, part, last);
                lemma_at(text@, last, end);
            }
            last > part && last == end
        }
        _ => false,
    }
}

/// Whether `text` is a number, whole.
#[verus_spec]
pub(crate) fn is_number(text: &str) -> bool {
    proof! { lemma_boundary_ends(text@); }
    number(text, 0, text_len(text))
}

/// Whether a match or comparison operator starts at `pos`; `!=` too.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::operator_at(text@, at(text@, pos)),
)]
pub(crate) fn operator_at(text: &str, pos: usize) -> bool {
    match next_char(text, pos) {
        Some((':' | '=' | '<' | '>', _)) => true,
        Some(('!', next)) => on(text, next, '='),
        _ => false,
    }
}

/// The end of `TO` at `pos`, between the bounds of a range: a whole word, but
/// that a `-` after it opens a negative number (`[-10 TO-5]`).
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r is Some <==> grammar::range_to(text@, at(text@, pos)),
        r matches Some(e) ==> boundary(text@, e) && at(text@, e) == at(text@, pos) + 2 && pos < e,
)]
pub(crate) fn range_to(text: &str, pos: usize) -> Option<usize> {
    proof! {
        lemma_words();
        is_ascii_chars_encode_utf8("to"@);
    }
    if !starts(text, pos, "to") {
        return None;
    }
    let end = pos + 2;
    if on(text, end, '-') || !runs_on_at(text, end) {
        Some(end)
    } else {
        None
    }
}

/// `address/digits` at `pos`, blanks around it, before a `]`: the network's
/// span.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r matches Some((from, end)) ==> boundary(text@, from) && boundary(text@, end) && pos <= from
            && from < end,
        grammar::cidr(text@, at(text@, pos)) == match r {
            Some((from, end)) => Some((at(text@, from), at(text@, end))),
            None => None,
        },
)]
pub(crate) fn cidr(text: &str, pos: usize) -> Option<(usize, usize)> {
    let from = run(text, pos, Class::Blank);
    let slash = run(text, from, Class::Address);
    proof! { lemma_at(text@, from, slash); }
    if slash == from {
        return None;
    }
    let Some(('/', digits)) = next_char(text, slash) else {
        return None;
    };
    let end = run(text, digits, Class::Digit);
    proof! {
        lemma_at(text@, digits, end);
        lemma_digits(text@, digits, end);
    }
    if end == digits || end - digits > 3 || !on(text, run(text, end, Class::Blank), ']') {
        return None;
    }
    Some((from, end))
}

verus! {

/// Digits are a byte each.
proof fn lemma_digits(t: Seq<char>, from: usize, end: usize)
    requires
        boundary(t, from),
        boundary(t, end),
        from <= end,
        at(t, end) == grammar::run(t, at(t, from), Class::Digit),
    ensures
        end - from == at(t, end) - at(t, from),
    decreases end - from,
{
    lemma_at(t, from, end);
    if at(t, from) < t.len() && grammar::digit(t[at(t, from)]) {
        lemma_step(t, from);
        assert(char_utf8_len(t[at(t, from)]) == 1);
        let next = (from + 1) as usize;
        lemma_run(t, at(t, from) + 1, Class::Digit);
        lemma_at(t, next, end);
        lemma_digits(t, next, end);
    }
}

/// A run goes on, inside the text, to where it ends.
pub proof fn lemma_run(t: Seq<char>, i: int, class: Class)
    requires
        0 <= i <= t.len(),
    ensures
        i <= grammar::run(t, i, class) <= t.len(),
        grammar::run(t, grammar::run(t, i, class), class) == grammar::run(t, i, class),
        grammar::run(t, i, class) < t.len() ==> !grammar::within(
            class,
            t[grammar::run(t, i, class)],
        ),
    decreases t.len() - i,
{
    if i < t.len() && grammar::within(class, t[i]) {
        lemma_run(t, i + 1, class);
    }
}

} // verus!

/// `LIMIT <n>` at `pos`, then the text's end.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::trailing_limit(text@, at(text@, pos)),
)]
fn trailing_limit(text: &str, pos: usize) -> bool {
    proof! {
        lemma_words();
        is_ascii_chars_encode_utf8("limit"@);
    }
    if !starts(text, pos, "limit") {
        return false;
    }
    let word = pos + 5;
    let count = run(text, word, Class::Blank);
    let end = run(text, count, Class::Digit);
    let last = run(text, end, Class::Blank);
    proof! {
        lemma_at(text@, word, count);
        lemma_at(text@, count, end);
        lemma_at(text@, last, last);
    }
    count > word && end > count && last == text_len(text)
}

/// `AS <name>` at `pos`, then the text's end, a `|`, `GROUP-BY`, `ORDER-BY` or
/// `LIMIT`: a statement's alias (`WHERE vendor:"x" AS t`).
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::statement_alias(text@, at(text@, pos)),
)]
fn statement_alias(text: &str, pos: usize) -> bool {
    proof! {
        lemma_words();
        is_ascii_chars_encode_utf8("as"@);
    }
    if !starts(text, pos, "as") {
        return false;
    }
    let word = pos + 2;
    let name = run(text, word, Class::Blank);
    proof! { lemma_at(text@, word, name); }
    if name == word {
        return false;
    }
    let Some((first, rest)) = next_char(text, name) else {
        return false;
    };
    if !(letter(first) || first == '_') {
        return false;
    }
    let end = run(text, rest, Class::Name);
    let next = run(text, end, Class::Blank);
    proof! { lemma_at(text@, end, next); }
    match next_char(text, next) {
        None | Some(('|', _)) => true,
        Some(_) => next > end && (hyphen_word(text, next) || word_at(text, next, "limit")),
    }
}

/// Whether the query is in the advanced form, from its first character that
/// is no blank, `pos`: it opens with `SELECT`, `WHERE`, `FROM` or `FOREACH`,
/// or has a pipe, a `GROUP-BY`, an `ORDER-BY`, a statement's `AS <name>` or a
/// trailing `LIMIT <n>` outside strings and brackets, each a whole word.
#[verus_spec(r =>
    requires
        boundary(text@, pos),
    ensures
        r == grammar::is_advanced(text@, at(text@, pos)),
)]
pub(crate) fn is_advanced(text: &str, pos: usize) -> bool {
    proof! {
        lemma_words();
        lemma_boundary_ends(text@);
    }
    word_at(text, pos, "select")
        || word_at(text, pos, "where")
        || word_at(text, pos, "from")
        || word_at(text, pos, "foreach")
        || signs(text)
}

/// Whether a sign of a statement stands in `text` outside strings and brackets.
#[verus_spec(r => ensures r == grammar::signs(text@, 0, 0))]
fn signs(text: &str) -> bool {
    let mut i: usize = 0;
    let (mut opened, mut closed): (usize, usize) = (0, 0);
    // Whether the character before `i` makes a word there longer.
    let mut inside = false;
    proof! { lemma_boundary_ends(text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            boundary(text@, i),
            0 <= at(text@, i) <= text@.len(),
            opened <= i,
            closed <= i,
            i == 0 <==> at(text@, i) == 0,
            inside == (at(text@, i) > 0 && grammar::runs_on(text@[at(text@, i) - 1])),
            grammar::signs(text@, 0, 0) == grammar::signs(text@, at(text@, i), opened - closed),
        decreases text@.len() - at(text@, i),
    ))]
    loop {
        let Some((c, next)) = next_char(text, i) else {
            return false;
        };
        if c == '"' || c == '\'' {
            // An unterminated string is an error: nothing after it is read.
            let Some(end) = string_end(text, i) else {
                return false;
            };
            proof! { lemma_at(text@, i, end); }
            i = end;
            inside = false;
            continue;
        }
        if c == '(' || c == '[' || c == '{' {
            opened += 1;
        } else if c == ')' || c == ']' || c == '}' {
            closed += 1;
        } else if opened == closed
            && (c == '|'
                || (!inside
                    && (hyphen_word(text, i)
                        || trailing_limit(text, i)
                        || (i > 0 && statement_alias(text, i)))))
        {
            return true;
        }
        inside = runs_on(c);
        i = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What the proof takes on trust: which characters past ASCII are letters
    /// or digits.
    #[test]
    fn a_word_runs_on_into_a_letter_of_any_script() {
        for c in ['é', 'ß', '中', 'ا', '٣', '²'] {
            assert!(wide_alphanumeric(c) && runs_on(c), "{c:?}");
        }
        for c in ['\u{a0}', '😀', '«', '\u{300}', '\u{feff}', '\u{2003}'] {
            assert!(!wide_alphanumeric(c) && !runs_on(c), "{c:?}");
        }
    }

    #[test]
    fn a_character_is_read_whole() {
        let text = "aé中😀";
        let mut read = Vec::new();
        let mut pos = 0;
        while let Some((c, next)) = next_char(text, pos) {
            read.push((c, next));
            pos = next;
        }
        assert_eq!(read, [('a', 1), ('é', 3), ('中', 6), ('😀', 10)]);
    }
}
