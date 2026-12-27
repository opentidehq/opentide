//! Words, as Elasticsearch's standard analyzer cuts a text of a query. Measured
//! (`_analyze`, 9.5.6): what it does with each character here is the vendor's, and that
//! the code cuts by it is proved.

use vstd::prelude::*;

use opentide_mir::spelled;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use super::is_letter;
#[cfg(verus_keep_ghost)]
use super::letter;
#[cfg(verus_keep_ghost)]
use crate::kuery::meaning::folds_apart;
#[cfg(verus_keep_ghost)]
use crate::pattern::views;

/// What a character is to the analyzer.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Is {
    /// A letter.
    Letter,
    /// A digit.
    Digit,
    /// `_`, which joins and is no word alone.
    Under,
    /// Part of a word between two letters, or two digits: which of them.
    Joins(bool, bool),
    /// Never in a word.
    Apart,
}

verus! {

/// What a character is to the analyzer; none for one that is not followed: whether it is a
/// word of its own, or how its case folds.
pub closed spec fn kind_of(c: char) -> Option<Is> {
    if c == '_' {
        Some(Is::Under)
    } else if c == '.' || c == '\'' {
        Some(Is::Joins(true, true))
    } else if c == ':' {
        Some(Is::Joins(true, false))
    } else if c == ',' || c == ';' {
        Some(Is::Joins(false, true))
    } else if '0' <= c <= '9' {
        Some(Is::Digit)
    } else if 'a' <= c <= 'z' || 'A' <= c <= 'Z' {
        Some(Is::Letter)
    } else if c <= '\u{7f}' {
        Some(Is::Apart)
    } else if c == '\u{a0}' || '\u{2010}' <= c <= '\u{2015}' || c == '“' || c == '”' {
        // Dashes, and the quotes that join nothing.
        Some(Is::Apart)
    } else if folds_apart(c) {
        None
    } else if c < '\u{530}' && letter(c) {
        // Latin and Cyrillic.
        Some(Is::Letter)
    } else {
        None
    }
}

/// Whether the character at a place of a text is this.
pub open spec fn is_at(text: Text, i: int, is: Is) -> bool {
    0 <= i < text.len() && kind_of(text[i]) == Some(is)
}

/// Whether the character at a place of a text is in a word: a letter, a digit or `_`, or one
/// that joins the two beside it.
pub closed spec fn in_word(text: Text, i: int) -> bool {
    match kind_of(text[i]) {
        Some(Is::Letter) | Some(Is::Digit) | Some(Is::Under) => true,
        Some(Is::Joins(letters, digits)) => {
            ||| letters && is_at(text, i - 1, Is::Letter) && is_at(text, i + 1, Is::Letter)
            ||| digits && is_at(text, i - 1, Is::Digit) && is_at(text, i + 1, Is::Digit)
        },
        _ => false,
    }
}

/// Where the word ends that a place is in.
pub closed spec fn word_end(text: Text, i: int) -> int
    decreases text.len() - i,
{
    if 0 <= i < text.len() && in_word(text, i) {
        word_end(text, i + 1)
    } else {
        i
    }
}

/// A word ends in its text, and not before where it is looked for.
pub proof fn lemma_word_end(text: Text, i: int)
    requires
        0 <= i <= text.len(),
    ensures
        i <= word_end(text, i) <= text.len(),
    decreases text.len() - i,
{
    if i < text.len() && in_word(text, i) {
        lemma_word_end(text, i + 1);
    }
}

#[via_fn]
proof fn words_from_ends(text: Text, i: int) {
    if 0 <= i < text.len() {
        lemma_word_end(text, i);
    }
}

/// The words of a text from a place on. "`_` joins words and is none."
pub closed spec fn words_from(text: Text, i: int) -> Seq<Text>
    decreases text.len() - i,
    via words_from_ends
{
    let end = word_end(text, i);
    if i < 0 || i >= text.len() {
        Seq::empty()
    } else if end <= i {
        words_from(text, i + 1)
    } else {
        let word = text.subrange(i, end);
        if exists|k: int| 0 <= k < word.len() && #[trigger] word[k] != '_' {
            seq![word] + words_from(text, end)
        } else {
            words_from(text, end)
        }
    }
}

/// The words the analyzer cuts a text of the query into; none where it has a character that
/// is not followed.
pub closed spec fn words_of(text: Text) -> Option<Seq<Text>> {
    if forall|i: int| 0 <= i < text.len() ==> kind_of(#[trigger] text[i]) is Some {
        Some(words_from(text, 0))
    } else {
        None
    }
}

/// Whether a text may have no word, by its characters: none of them is surely in one.
pub closed spec fn unsure(text: Text) -> bool {
    forall|i: int| 0 <= i < text.len() ==> !letter(#[trigger] text[i]) && !('0' <= text[i] <= '9')
}

/// Whether a character of a text is one that no word has.
pub open spec fn has_apart(text: Text) -> bool {
    exists|k: int| #[trigger] is_at(text, k, Is::Apart)
}

/// Whether a character of a pattern is one that no word has; none where one is not followed.
pub closed spec fn never_in_a_word(pieces: Seq<Text>) -> Option<bool> {
    if forall|i: int, k: int|
        0 <= i < pieces.len() && 0 <= k < pieces[i].len() ==> kind_of(
            #[trigger] pieces[i][k],
        ) is Some {
        Some(exists|i: int| 0 <= i < pieces.len() && has_apart(#[trigger] pieces[i]))
    } else {
        None
    }
}

/// The characters that join two letters or two digits, between those they join, as a regular
/// expression has them.
pub open spec fn joint() -> Text {
    r"(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d)"@
}

/// A character of a pattern of a word: one that joins does so only between two letters, or
/// two digits.
pub open spec fn character(c: char) -> Text {
    let letters = r"(?<=[^\W\d_])\"@ + seq![c] + r"(?=[^\W\d_])"@;
    let digits = r"(?<=\d)\"@ + seq![c] + r"(?=\d)"@;
    match kind_of(c) {
        Some(Is::Joins(true, true)) => "(?:"@ + letters + "|"@ + digits + ")"@,
        Some(Is::Joins(true, false)) => "(?:"@ + letters + ")"@,
        Some(Is::Joins(false, true)) => "(?:"@ + digits + ")"@,
        Some(Is::Joins(false, false)) => "(?:)"@,
        _ => seq![c],
    }
}

/// The characters of a text, each so.
pub open spec fn characters(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        characters(text.drop_last()) + character(text.last())
    }
}

/// The texts of a pattern with anything that may be in a word between them.
pub open spec fn with_gaps(pieces: Seq<Text>) -> Text
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::empty()
    } else {
        with_gaps(pieces.drop_last()) + (if pieces.len() > 1 {
            r"(?:\w|"@ + joint() + ")*"@
        } else {
            Seq::empty()
        }) + characters(pieces.last())
    }
}

/// A regular expression of a word like a pattern: it begins where no word goes on, has a
/// letter or a digit, then the pattern, and ends where the word does.
pub closed spec fn word_expression(pieces: Seq<Text>) -> Text {
    r"(?<!\w)(?!(?<=[^\W\d_][.:'’·])(?=[^\W\d_])|(?<=\d[.,;'’])(?=\d))(?=(?:\w|"@ + joint()
        + r")*[^\W_])"@ + with_gaps(pieces) + r"(?!\w|"@ + joint() + ")"@
}

} // verus!

/// What a character is to the analyzer; none for one that is not followed.
#[verus_spec(r =>
    ensures
        r == kind_of(c),
)]
pub(crate) fn is(c: char) -> Option<Is> {
    Some(match c {
        '_' => Is::Under,
        '.' | '\'' => Is::Joins(true, true),
        ':' => Is::Joins(true, false),
        ',' | ';' => Is::Joins(false, true),
        c if c.is_ascii_digit() => Is::Digit,
        c if c.is_ascii_alphabetic() => Is::Letter,
        c if c.is_ascii() => Is::Apart,
        // Dashes, and the quotes that join nothing.
        '\u{a0}' | '\u{2010}'..='\u{2015}' | '“' | '”' => Is::Apart,
        c if crate::kuery::words::folds_apart(c) => return None,
        // Latin and Cyrillic.
        c if c < '\u{530}' && is_letter(c) => Is::Letter,
        _ => return None,
    })
}

/// Whether the character at a place of a text is in a word.
#[verus_spec(r =>
    requires
        n < s@.len(),
    ensures
        r == in_word(s@, n as int),
)]
fn within(s: &[char], n: usize) -> bool {
    match is(s[n]) {
        Some(Is::Letter | Is::Digit | Is::Under) => true,
        Some(Is::Joins(letters, digits)) => {
            if n == 0 || n + 1 >= s.len() {
                return false;
            }
            let around = (is(s[n - 1]), is(s[n + 1]));
            letters && matches!(around, (Some(Is::Letter), Some(Is::Letter)))
                || digits && matches!(around, (Some(Is::Digit), Some(Is::Digit)))
        }
        _ => false,
    }
}

/// Where the word ends that a place is in, and whether it has more than `_` from there on.
#[verus_spec(r =>
    requires
        from <= s@.len(),
    ensures
        from <= r.0 <= s@.len(),
        r.0 == word_end(s@, from as int),
        r.1 == exists|k: int| from <= k < r.0 && #[trigger] s@[k] != '_',
)]
fn reach(s: &[char], from: usize) -> (usize, bool) {
    let (mut i, mut more) = (from, false);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= s@.len(),
            word_end(s@, i as int) == word_end(s@, from as int),
            more == exists|k: int| from <= k < i && #[trigger] s@[k] != '_',
        decreases s@.len() - i
    ))]
    while i < s.len() && within(s, i) {
        more = more || s[i] != '_';
        i += 1;
    }
    (i, more)
}

/// Whether every character of a text is followed.
#[verus_spec(r =>
    ensures
        r == forall|i: int| 0 <= i < s@.len() ==> kind_of(#[trigger] s@[i]) is Some,
)]
fn every_followed(s: &[char]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            forall|k: int| 0 <= k < i ==> kind_of(#[trigger] s@[k]) is Some,
        decreases s@.len() - i
    ))]
    while i < s.len() {
        if is(s[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// The words of a text, each by itself.
#[verus_spec(r =>
    ensures
        match r {
            Some(all) => words_of(text@) == Some(all@.map_values(|word: String| word@)),
            None => words_of(text@) is None,
        },
)]
pub(crate) fn each_word(text: &str) -> Option<Vec<String>> {
    let s = spelled::characters(text);
    if !every_followed(s.as_slice()) {
        return None;
    }
    let mut words: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert(words@.map_values(|word: String| word@) + words_from(s@, 0) =~= words_from(s@, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == text@,
            words@.map_values(|word: String| word@) + words_from(s@, i as int) == words_from(s@, 0),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let (end, more) = reach(s.as_slice(), i);
        proof_decl! { let ghost before = words@.map_values(|word: String| word@); }
        proof! { lemma_next_word(s@, i as int); }
        if more {
            words.push(spelled::part(s.as_slice(), i, end));
            proof! {
                let word = s@.subrange(i as int, end as int);
                assert(words@.map_values(|word: String| word@) =~= before.push(word));
                assert(before.push(word) + words_from(s@, end as int) =~= before + (seq![word] + words_from(s@, end as int)));
            }
        }
        i = if end == i { i + 1 } else { end };
    }
    proof! {
        assert(words_from(s@, i as int) =~= Seq::empty());
        assert(words@.map_values(|word: String| word@) + Seq::<Text>::empty() =~= words@.map_values(|word: String| word@));
    }
    Some(words)
}

/// Whether a text has a character that no word has; none where one is not followed.
#[verus_spec(r =>
    ensures
        match r {
            Some(apart) => apart == has_apart(text@)
                && forall|k: int| 0 <= k < text@.len() ==> kind_of(#[trigger] text@[k]) is Some,
            None => exists|k: int| 0 <= k < text@.len() && kind_of(#[trigger] text@[k]) is None,
        },
)]
fn apart_in(text: &str) -> Option<bool> {
    let s = spelled::characters(text);
    let (mut i, mut apart) = (0, false);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == text@,
            apart == exists|k: int| 0 <= k < i && #[trigger] is_at(text@, k, Is::Apart),
            forall|k: int| 0 <= k < i ==> kind_of(#[trigger] text@[k]) is Some,
        decreases s@.len() - i
    ))]
    while i < s.len() {
        let kind = is(s[i])?;
        proof! { assert(is_at(text@, i as int, Is::Apart) == (kind == Is::Apart)); }
        apart = apart || matches!(kind, Is::Apart);
        i += 1;
    }
    Some(apart)
}

/// Whether a character of a pattern is one that no word has. `None` where one is
/// not followed.
#[verus_spec(r =>
    ensures
        r == never_in_a_word(views(pieces@)),
)]
pub(crate) fn never(pieces: &[String]) -> Option<bool> {
    let (mut i, mut apart) = (0, false);
    proof_decl! { let ghost all = views(pieces@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            all == views(pieces@),
            apart == exists|p: int| 0 <= p < i && has_apart(#[trigger] all[p]),
            forall|p: int, k: int|
                0 <= p < i && 0 <= k < all[p].len() ==> kind_of(#[trigger] all[p][k]) is Some,
        decreases pieces@.len() - i
    ))]
    while i < pieces.len() {
        proof! { assert(all[i as int] == pieces@[i as int]@); }
        let one = apart_in(&pieces[i])?;
        apart = apart || one;
        i += 1;
    }
    Some(apart)
}

/// Adds the characters that join, between those they join.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + joint(),
)]
fn push_joint(out: &mut String) {
    out.push_str(r"(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d)");
}

/// Adds a character of a pattern of a word.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + character(c),
)]
fn push_character(out: &mut String, c: char) {
    proof_decl! { let ghost before = out@; }
    let Some(Is::Joins(letters, digits)) = is(c) else {
        out.push(c);
        proof! { assert(out@ =~= before + seq![c]); }
        return;
    };
    out.push_str("(?:");
    if letters {
        out.push_str(r"(?<=[^\W\d_])\");
        out.push(c);
        out.push_str(r"(?=[^\W\d_])");
    }
    if letters && digits {
        out.push('|');
    }
    if digits {
        out.push_str(r"(?<=\d)\");
        out.push(c);
        out.push_str(r"(?=\d)");
    }
    out.push(')');
    proof! {
        reveal_strlit("|");
        reveal_strlit(")");
        assert(out@ =~= before + character(c));
    }
}

/// Adds the characters of a text, each so.
#[verus_spec(
    ensures
        final(out)@ == old(out)@ + characters(text@),
)]
fn push_characters(out: &mut String, text: &str) {
    let s = spelled::characters(text);
    let mut i = 0;
    proof_decl! { let ghost before = out@; }
    proof! { assert(before + characters(s@.take(0)) =~= before); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == text@,
            out@ == before + characters(s@.take(i as int)),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        push_character(out, s[i]);
        proof! {
            let now = s@.take(i + 1);
            assert(now.drop_last() =~= s@.take(i as int));
            assert(now.last() == s@[i as int]);
            assert(out@ =~= before + characters(now));
        }
        i += 1;
    }
    proof! { assert(s@.take(s@.len() as int) =~= s@); }
}

/// A regular expression of a word like a pattern, for where a part of the pattern
/// is no word by itself: `.exe` is in the word `a.exe` and not in `1.exe`.
#[verus_spec(r =>
    ensures
        r@ == word_expression(views(pieces@)),
)]
pub(crate) fn word(pieces: &[String]) -> String {
    let mut out = String::new();
    // It begins where no word goes on, and has a letter or digit.
    out.push_str(r"(?<!\w)(?!(?<=[^\W\d_][.:'’·])(?=[^\W\d_])|(?<=\d[.,;'’])(?=\d))(?=(?:\w|");
    push_joint(&mut out);
    out.push_str(r")*[^\W_])");
    let mut i = 0;
    proof_decl! {
        let ghost all = views(pieces@);
        let ghost begun = out@;
    }
    proof! { assert(begun + with_gaps(all.take(0)) =~= begun); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= pieces@.len(),
            all == views(pieces@),
            out@ == begun + with_gaps(all.take(i as int)),
        decreases pieces@.len() - i
    ))]
    while i < pieces.len() {
        proof_decl! { let ghost before = out@; }
        if i > 0 {
            out.push_str(r"(?:\w|");
            push_joint(&mut out);
            out.push_str(")*");
        }
        proof_decl! { let ghost gap = if i > 0 { r"(?:\w|"@ + joint() + ")*"@ } else { Seq::empty() }; }
        proof! { assert(out@ =~= before + gap); }
        push_characters(&mut out, &pieces[i]);
        proof! {
            let now = all.take(i + 1);
            assert(now.drop_last() =~= all.take(i as int));
            assert(now.last() == pieces@[i as int]@);
            assert(out@ =~= begun + with_gaps(now));
        }
        i += 1;
    }
    proof! { assert(all.take(all.len() as int) =~= all); }
    out.push_str(r"(?!\w|");
    push_joint(&mut out);
    out.push(')');
    proof! {
        reveal_strlit(")");
        assert(out@ =~= word_expression(all));
    }
    out
}

/// Whether a text may have no word: no character of it is surely in one.
#[verus_spec(r =>
    ensures
        r == unsure(text@),
)]
pub(crate) fn doubtful(text: &str) -> bool {
    let s = spelled::characters(text);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            s@ == text@,
            forall|k: int| 0 <= k < i ==> !letter(#[trigger] text@[k]) && !('0' <= text@[k] <= '9'),
        decreases s@.len() - i
    ))]
    while i < s.len() {
        if is_letter(s[i]) || s[i].is_ascii_digit() {
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// The first word from a place on, and where the next one is looked for.
proof fn lemma_next_word(text: Text, i: int)
    requires
        0 <= i < text.len(),
    ensures
        ({
            let end = word_end(text, i);
            let next = if end == i {
                i + 1
            } else {
                end
            };
            words_from(text, i) == if exists|k: int| i <= k < end && #[trigger] text[k] != '_' {
                seq![text.subrange(i, end)] + words_from(text, next)
            } else {
                words_from(text, next)
            }
        }),
{
    lemma_word_end(text, i);
    let end = word_end(text, i);
    let word = text.subrange(i, end);
    if exists|k: int| i <= k < end && #[trigger] text[k] != '_' {
        let k = choose|k: int| i <= k < end && #[trigger] text[k] != '_';
        assert(word[k - i] != '_');
    }
    if exists|k: int| 0 <= k < word.len() && #[trigger] word[k] != '_' {
        let k = choose|k: int| 0 <= k < word.len() && #[trigger] word[k] != '_';
        assert(text[i + k] != '_');
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::{Is, doubtful, each_word, is, never, word};

    #[test]
    fn each_character_is_what_the_analyzer_takes_it_for() {
        for (c, what) in [
            ('_', Some(Is::Under)),
            ('.', Some(Is::Joins(true, true))),
            ('\'', Some(Is::Joins(true, true))),
            (':', Some(Is::Joins(true, false))),
            (',', Some(Is::Joins(false, true))),
            (';', Some(Is::Joins(false, true))),
            ('0', Some(Is::Digit)),
            ('9', Some(Is::Digit)),
            ('a', Some(Is::Letter)),
            ('z', Some(Is::Letter)),
            ('A', Some(Is::Letter)),
            ('Z', Some(Is::Letter)),
            (' ', Some(Is::Apart)),
            ('-', Some(Is::Apart)),
            ('/', Some(Is::Apart)),
            ('@', Some(Is::Apart)),
            ('\u{7f}', Some(Is::Apart)),
            ('\u{a0}', Some(Is::Apart)),
            ('\u{2010}', Some(Is::Apart)),
            ('\u{2015}', Some(Is::Apart)),
            ('“', Some(Is::Apart)),
            ('”', Some(Is::Apart)),
            ('é', Some(Is::Letter)),
            ('Ł', Some(Is::Letter)),
            // The last letter before the scripts that are not followed, and a later one.
            ('\u{52f}', Some(Is::Letter)),
            ('\u{530}', None),
            ('\u{531}', None),
            ('\u{ab}', None),
            ('\u{80}', None),
            ('·', None),
            ('’', None),
            ('\u{200f}', None),
            ('\u{2016}', None),
            ('日', None),
            // Letters that the index keeps apart from their other cases.
            ('İ', None),
            ('µ', None),
            // A mark, which `char::is_alphabetic` takes for a letter.
            ('\u{345}', None),
            ('\u{363}', None),
            ('Σ', None),
        ] {
            assert!(is(c) == what, "{c:?}");
        }
    }

    /// As `_analyze` of Elasticsearch 9.5.6 cuts them.
    #[test]
    fn a_text_is_cut_as_the_index_cuts_it() {
        let cases: [(&str, &[&str]); 30] = [
            ("The quick Brown-fox", &["The", "quick", "Brown", "fox"]),
            ("foo_bar foo.bar a'b", &["foo_bar", "foo.bar", "a'b"]),
            (
                "10.0.0.1 1,5 a.1 1.a",
                &["10.0.0.1", "1,5", "a", "1", "1", "a"],
            ),
            (r"C:\Windows a:b", &["C", "Windows", "a:b"]),
            ("_ __ a_ .a. '", &["a_", "a"]),
            ("", &[]),
            ("été – x", &["été", "x"]),
            ("a", &["a"]),
            (" a ", &["a"]),
            ("_", &[]),
            ("_a_ __1", &["_a_", "__1"]),
            (".a", &["a"]),
            ("a.", &["a"]),
            (".1", &["1"]),
            ("1.", &["1"]),
            ("a..b", &["a", "b"]),
            ("a.b.c", &["a.b.c"]),
            ("a.b", &["a.b"]),
            ("1.2", &["1.2"]),
            ("1'2 a'1", &["1'2", "a", "1"]),
            ("1:2", &["1", "2"]),
            ("a:1", &["a", "1"]),
            ("a,b a;b", &["a", "b", "a", "b"]),
            ("1;2", &["1;2"]),
            ("1,a a,1", &["1", "a", "a", "1"]),
            // `_` is neither a letter nor a digit beside one that joins.
            ("a_.b", &["a_", "b"]),
            ("a._b", &["a", "_b"]),
            ("1_,2", &["1_", "2"]),
            ("é.é", &["é.é"]),
            ("a\u{a0}b\u{2010}c“d”", &["a", "b", "c", "d"]),
        ];
        for (text, words) in cases {
            let words: Vec<String> = words.iter().map(|&w| w.to_owned()).collect();
            assert_eq!(each_word(text), Some(words), "{text}");
        }
        for not_followed in ["日本", "a 日", "日 a", "a’b", "-σ"] {
            assert_eq!(each_word(not_followed), None, "{not_followed}");
        }
    }

    #[test]
    fn a_character_no_word_has_is_known() {
        let never = |pieces: &[&str]| {
            let pieces: Vec<String> = pieces.iter().map(|&p| p.to_owned()).collect();
            never(&pieces)
        };
        assert_eq!(never(&[]), Some(false));
        assert_eq!(never(&["", ""]), Some(false));
        assert_eq!(never(&["ab", "c_1"]), Some(false));
        assert_eq!(never(&["a.b:c,d;e'f"]), Some(false));
        assert_eq!(never(&["a-", ""]), Some(true));
        assert_eq!(never(&["a b"]), Some(true));
        assert_eq!(never(&["-a", "b"]), Some(true));
        assert_eq!(never(&["a", "-"]), Some(true));
        assert_eq!(never(&["日", ""]), None);
        assert_eq!(never(&["-日"]), None);
        assert_eq!(never(&["-", "日"]), None);
    }

    #[test]
    fn a_word_like_a_pattern_is_a_regular_expression() {
        const JOINT: &str = r"(?<=[^\W\d_])[.:'’·](?=[^\W\d_])|(?<=\d)[.,;'’](?=\d)";
        let begun = format!(
            r"(?<!\w)(?!(?<=[^\W\d_][.:'’·])(?=[^\W\d_])|(?<=\d[.,;'’])(?=\d))(?=(?:\w|{JOINT})*[^\W_])"
        );
        let gap = format!(r"(?:\w|{JOINT})*");
        let end = format!(r"(?!\w|{JOINT})");
        let both = |c: char| format!(r"(?:(?<=[^\W\d_])\{c}(?=[^\W\d_])|(?<=\d)\{c}(?=\d))");
        let letters = r"(?:(?<=[^\W\d_])\:(?=[^\W\d_]))";
        let digits = |c: char| format!(r"(?:(?<=\d)\{c}(?=\d))");
        for (pieces, middle) in [
            (vec![], String::new()),
            (vec![""], String::new()),
            (vec!["a_1é"], "a_1é".to_owned()),
            (vec!["f", "r"], format!("f{gap}r")),
            (vec!["", "exe"], format!("{gap}exe")),
            (vec!["a", "b", ""], format!("a{gap}b{gap}")),
            (vec!["1.", ""], format!("1{}{gap}", both('.'))),
            (vec!["a'b"], format!("a{}b", both('\''))),
            (vec![":a"], format!("{letters}a")),
            (vec!["1,2;3"], format!("1{}2{}3", digits(','), digits(';'))),
        ] {
            let pieces: Vec<String> = pieces.into_iter().map(str::to_owned).collect();
            assert_eq!(word(&pieces), format!("{begun}{middle}{end}"), "{pieces:?}");
        }
    }

    #[test]
    fn a_text_without_a_letter_or_a_digit_may_have_no_word() {
        for may in ["-", "", " _ ", "\u{1f600}", "\u{345}", "- \u{301}"] {
            assert!(doubtful(may), "{may}");
        }
        for not in ["a", "- 1", "é", "日", "0", "9", "-z", "a-"] {
            assert!(!doubtful(not), "{not}");
        }
    }
}
