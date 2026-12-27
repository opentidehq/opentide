//! What the text of a term, a phrase or a number says: its escapes, its
//! wildcards, and the signs that make it something else than a value.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text.

use opentide_mir::{Tokenizer, all_words as cut_words, category};
#[cfg(verus_keep_ghost)]
use opentide_semantics::breaks::uax29;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, cut as cut_at, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::words::Case;
#[cfg(verus_keep_ghost)]
use crate::words::Wildcards;

/// A character of a term, as the query writes it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Letter {
    /// A `"` that opens a phrase or closes it.
    Quote,
    /// Behind a `\`.
    Escaped(char),
    /// Between quotes.
    Quoted(char),
    /// By itself: `*` and `?` are wildcards, and `!`, `-`, `~`, `^`, `:` and `&`
    /// may be operators.
    Plain(char),
}

verus! {

/// Some terms, as the definition has them.
pub open spec fn terms(of: Seq<Vec<Letter>>) -> Seq<Seq<Letter>> {
    of.map_values(|one: Vec<Letter>| one@)
}

} // verus!
/// The characters of a term.
#[verus_spec(r =>
    ensures
        r@ == meaning::read(source@),
)]
pub fn read(source: &str) -> Vec<Letter> {
    let mut out: Vec<Letter> = Vec::new();
    let (mut quoted, mut escaped) = (false, false);
    proof! { assert(source@.skip(0) =~= source@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == source@,
            out@ + meaning::letters_of(source@.skip(iter.index() as int), quoted, escaped) =~= meaning::read(source@),
    ))]
    for c in source.chars() {
        proof_decl! { let ghost (before, rest, quotes, escapes) = (out@, source@.skip(iter.index() as int), quoted, escaped); }
        if escaped {
            out.push(Letter::Escaped(c));
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '"' {
            out.push(Letter::Quote);
            quoted = !quoted;
        } else if quoted {
            out.push(Letter::Quoted(c));
        } else {
            out.push(Letter::Plain(c));
        }
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= source@.skip(iter.index() as int + 1));
            assert(out@ + meaning::letters_of(rest.skip(1), quoted, escaped) =~= before + meaning::letters_of(rest, quotes, escapes));
        }
    }
    if escaped {
        out.push(Letter::Escaped('\\'));
    }
    proof! {
        assert(source@.skip(source@.len() as int) =~= Seq::empty());
        assert(out@ =~= meaning::read(source@));
    }
    out
}

/// The character a letter stands for.
#[verus_spec(r =>
    ensures
        r == match of {
            Letter::Quote => None,
            Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => Some(c),
        },
)]
const fn shown(of: Letter) -> Option<char> {
    match of {
        Letter::Quote => None,
        Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => Some(c),
    }
}

/// The text of a term, its escapes and quotes taken away.
#[verus_spec(r =>
    ensures
        r@ == meaning::text_of(of@),
)]
pub fn text(of: &[Letter]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out@ == meaning::text_of(of@.take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).drop_last() =~= of@.take(i as int)); }
        proof_decl! { let ghost before = out@; }
        if let Some(c) = shown(of[i]) {
            out.push(c);
        }
        proof! { assert(out@ =~= before + meaning::shown(of@[i as int])); }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a letter is this character, by itself.
#[verus_spec(r =>
    ensures
        r == (of == Letter::Plain(c)),
)]
fn is(of: Letter, c: char) -> bool {
    match of {
        Letter::Plain(own) => own == c,
        _ => false,
    }
}

/// Whether a term has it.
#[verus_spec(r =>
    ensures
        r == meaning::has(of@, c),
)]
pub fn has(of: &[Letter], c: char) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != Letter::Plain(c),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if is(of[i], c) {
            proof! { assert(of@[i as int] == Letter::Plain(c)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether it has two side by side.
#[verus_spec(r =>
    ensures
        r == meaning::twice(of@, c),
)]
pub fn twice(of: &[Letter], c: char) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i,
            forall|k: int| 0 < k < i && k < of@.len() ==> !(of@[k - 1] == Letter::Plain(c) && #[trigger] of@[k] == Letter::Plain(c)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if is(of[i - 1], c) && is(of[i], c) {
            proof! { assert(of@[i as int] == Letter::Plain(c)); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether it has `&&` together with something that no page combines with it.
/// `negated` says whether a negation stands before the term.
#[verus_spec(r =>
    ensures
        r == meaning::crossed(of@, negated),
)]
pub fn crossed(of: &[Letter], negated: bool) -> bool {
    twice(of, '&')
        && (twice(of, '*')
            || has(of, '?')
            || negated
            || denied(of)
            || touched(of)
            || (has(of, '*') && !each_one_word(&sides(of))))
}

/// Whether a `&&` stands behind a `!`.
#[verus_spec(r =>
    ensures
        r == meaning::denied(of@),
)]
fn denied(of: &[Letter]) -> bool {
    let mut bang = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            bang == exists|k: int| 0 <= k < i && #[trigger] of@[k] == Letter::Plain('!'),
            forall|k: int, j: int| 0 <= k < j < i ==> !(#[trigger] of@[k] == Letter::Plain('!') && #[trigger] meaning::joins(of@, j)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if bang && joins(of, i) {
            return true;
        }
        if is(of[i], '!') {
            proof! { assert(of@[i as int] == Letter::Plain('!')); }
            bang = true;
        }
        i += 1;
    }
    false
}

/// Whether a `&&` has a sign behind it, or an escaped space on either side.
#[verus_spec(r =>
    ensures
        r == meaning::touched(of@),
)]
fn touched(of: &[Letter]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> !(#[trigger] meaning::touched_at(of@, k)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let before = i > 0 && matches!(of[i - 1], Letter::Escaped(' '));
        let behind = i + 1 < of.len()
            && matches!(of[i + 1], Letter::Escaped(' ') | Letter::Plain('-' | '+'));
        if joins(of, i) && (before || behind) {
            proof! { assert(meaning::touched_at(of@, i as int)); }
            return true;
        }
        proof! { assert(!meaning::touched_at(of@, i as int)); }
        i += 1;
    }
    false
}

/// Whether it has a wildcard.
#[verus_spec(r =>
    ensures
        r == meaning::wild(of@),
)]
pub fn wild(of: &[Letter]) -> bool {
    has(of, '*') || has(of, '?')
}

/// Whether it is `*` alone, or several.
#[verus_spec(r =>
    ensures
        r == meaning::starred(of@),
)]
pub fn starred(of: &[Letter]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] of@[k] == Letter::Plain('*'),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !is(of[i], '*') {
            return false;
        }
        i += 1;
    }
    i > 0
}

/// Whether a term is a phrase and nothing else.
#[verus_spec(r =>
    ensures
        r == meaning::alone(of@),
)]
pub fn alone(of: &[Letter]) -> bool {
    if of.len() < 2 || !matches!(of[0], Letter::Quote) || !matches!(of[of.len() - 1], Letter::Quote)
    {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= of.len() - 1,
            forall|k: int| 0 < k < i ==> !((#[trigger] of@[k]) is Quote),
        decreases of.len() - i
    ))]
    while i < of.len() - 1 {
        if matches!(of[i], Letter::Quote) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether it has a phrase glued to other text.
#[verus_spec(r =>
    ensures
        r == meaning::glued(of@),
)]
pub fn glued(of: &[Letter]) -> bool {
    if alone(of) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            !meaning::alone(of@),
            forall|k: int| 0 <= k < i ==> !((#[trigger] of@[k]) is Quote),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if matches!(of[i], Letter::Quote) {
            proof! { assert(of@[i as int] is Quote); }
            return true;
        }
        i += 1;
    }
    false
}

/// A term whose quotes group its text.
#[verus_spec(r =>
    ensures
        r@ == meaning::grouped(of@),
)]
pub fn grouped(of: &[Letter]) -> Vec<Letter> {
    proof! { reveal(Seq::filter); }
    let mut out: Vec<Letter> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out@ == meaning::grouped(of@.take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! {
            reveal(Seq::filter);
            assert(of@.take(i + 1).drop_last() =~= of@.take(i as int));
        }
        if !matches!(of[i], Letter::Quote) {
            out.push(of[i]);
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// A term whose quotes are characters of it.
#[verus_spec(r =>
    ensures
        r@ == meaning::as_characters(of@),
)]
pub fn as_characters(of: &[Letter]) -> Vec<Letter> {
    let mut out: Vec<Letter> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out@ =~= meaning::as_characters(of@.take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let one = match of[i] {
            Letter::Quote => Letter::Escaped('"'),
            Letter::Quoted(c) => Letter::Plain(c),
            one => one,
        };
        out.push(one);
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// The part of a term from here to there.
#[verus_spec(r =>
    requires
        from <= to <= of.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
fn part(of: &[Letter], from: usize, to: usize) -> Vec<Letter> {
    let mut out: Vec<Letter> = Vec::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of.len(),
            out@ =~= of@.subrange(from as int, i as int),
        decreases to - i
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
    }
    out
}

/// What is before the one `!` of a term, and what is behind it.
#[verus_spec(r =>
    ensures
        match r {
            Some((value, rest)) => meaning::one_bang(of@) && value@ == of@.take(meaning::bang(of@))
                && rest@ == of@.skip(meaning::bang(of@) + 1),
            None => !meaning::one_bang(of@),
        },
)]
pub fn around_bang(of: &[Letter]) -> Option<(Vec<Letter>, Vec<Letter>)> {
    let mut at: Option<usize> = None;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            match at {
                None => forall|k: int| 0 <= k < i ==> #[trigger] of@[k] != Letter::Plain('!'),
                Some(at) => at < i && of@[at as int] == Letter::Plain('!') && forall|k: int|
                    0 <= k < i && #[trigger] of@[k] == Letter::Plain('!') ==> k == at,
            },
        decreases of.len() - i
    ))]
    while i < of.len() {
        if is(of[i], '!') {
            if at.is_some() {
                proof! { assert(of@[at->0 as int] == of@[i as int]); }
                return None;
            }
            at = Some(i);
        }
        i += 1;
    }
    let at = at?;
    if at == 0 || at + 1 >= of.len() {
        proof! { assert(of@[at as int] == Letter::Plain('!')); }
        return None;
    }
    proof! {
        assert(meaning::around_bang(of@, at as int));
        assert(meaning::bang(of@) == at);
        assert(of@.subrange(0, at as int) =~= of@.take(at as int));
        assert(of@.subrange(at + 1, of@.len() as int) =~= of@.skip(at + 1));
    }
    Some((part(of, 0, at), part(of, at + 1, of.len())))
}

// ---- Patterns
verus! {

/// How a `glob` pattern writes a letter: a wildcard as it is, and a character
/// that would be read as one behind a `\`.
pub open spec fn as_glob(of: Letter) -> Text {
    match of {
        Letter::Quote => Seq::empty(),
        Letter::Plain('*') => seq!['*'],
        Letter::Plain('?') => seq!['?'],
        Letter::Escaped(c) | Letter::Quoted(c) | Letter::Plain(c) => if c == '*' || c == '?' || c
            == '\\' {
            seq!['\\', c]
        } else {
            seq![c]
        },
    }
}

/// A whole term so.
pub open spec fn glob_of(of: Seq<Letter>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        glob_of(of.drop_last()) + as_glob(of.last())
    }
}

/// The definition reads such a pattern as what the term asks for.
pub proof fn lemma_glob(of: Seq<Letter>, rest: Text, case: Case)
    ensures
        pieces(glob_of(of) + rest, Wildcards::StarMark, case) =~= meaning::pattern(of, case)
            + pieces(rest, Wildcards::StarMark, case),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(glob_of(of) + rest =~= rest);
    } else {
        let own = as_glob(of.last());
        lemma_glob(of.drop_last(), own + rest, case);
        assert(glob_of(of) + rest =~= glob_of(of.drop_last()) + (own + rest));
        let all = own + rest;
        if own.len() == 0 {
            assert(all =~= rest);
        } else if own.len() == 1 {
            assert(all[0] == own[0]);
            assert(all.skip(1) =~= rest);
        } else {
            assert(all[0] == own[0] && all[1] == own[1]);
            assert(all.skip(2) =~= rest);
        }
        assert(pieces(all, Wildcards::StarMark, case) =~= meaning::piece(of.last(), case) + pieces(
            rest,
            Wildcards::StarMark,
            case,
        ));
    }
}

/// The same of the pattern by itself.
pub proof fn lemma_glob_alone(of: Seq<Letter>, case: Case)
    ensures
        pieces(glob_of(of), Wildcards::StarMark, case) == meaning::pattern(of, case),
{
    lemma_glob(of, Seq::empty(), case);
    assert(glob_of(of) + Seq::<char>::empty() =~= glob_of(of));
    assert(pieces(Seq::<char>::empty(), Wildcards::StarMark, case) =~= Seq::empty());
}

/// And between two wildcards.
pub proof fn lemma_glob_between(of: Seq<Letter>, case: Case)
    ensures
        pieces(seq!['*'] + glob_of(of) + seq!['*'], Wildcards::StarMark, case) == seq![Piece::Run]
            + meaning::pattern(of, case) + seq![Piece::Run],
{
    let last = seq!['*'];
    let all = seq!['*'] + glob_of(of) + last;
    assert(last.skip(1) =~= Seq::empty());
    assert(pieces(last.skip(1), Wildcards::StarMark, case) =~= Seq::empty());
    assert(pieces(last, Wildcards::StarMark, case) =~= seq![Piece::Run]);
    lemma_glob(of, last, case);
    assert(all[0] == '*');
    assert(all.skip(1) =~= glob_of(of) + last);
    assert(pieces(all, Wildcards::StarMark, case) =~= seq![Piece::Run] + pieces(
        all.skip(1),
        Wildcards::StarMark,
        case,
    ));
    assert(pieces(all, Wildcards::StarMark, case) =~= seq![Piece::Run] + meaning::pattern(of, case)
        + seq![Piece::Run]);
}

} // verus!
/// A term as a `glob` pattern.
#[verus_spec(r =>
    ensures
        r@ == glob_of(of@),
)]
pub fn glob(of: &[Letter]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out@ == glob_of(of@.take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).drop_last() =~= of@.take(i as int)); }
        proof_decl! { let ghost before = out@; }
        if is(of[i], '*') {
            out.push('*');
        } else if is(of[i], '?') {
            out.push('?');
        } else if let Some(c) = shown(of[i]) {
            if c == '*' || c == '?' || c == '\\' {
                out.push('\\');
            }
            out.push(c);
        }
        proof! {
            let own = as_glob(of@[i as int]);
            assert(own.len() == 0 || own =~= seq![own[0]] || own =~= seq![own[0], own[1]]);
            assert(out@ =~= before + own);
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a character is written behind a `\` in a regular expression.
#[verus_spec(r =>
    ensures
        r == meaning::marks(c),
)]
fn marks(c: char) -> bool {
    (('!'..='/').contains(&c)
        || (':'..='@').contains(&c)
        || ('['..='`').contains(&c)
        || ('{'..='~').contains(&c))
        && c != '_'
        && c != '<'
        && c != '>'
}

/// A term as a regular expression: `any` for `*`, `one` for `?`.
#[verus_spec(r =>
    ensures
        r@ == meaning::expression(of@, any@, one@),
)]
pub fn expression(of: &[Letter], any: &str, one: &str) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            out@ == meaning::expression(of@.take(i as int), any@, one@),
        decreases of.len() - i
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).drop_last() =~= of@.take(i as int)); }
        proof_decl! { let ghost before = out@; }
        proof! { assert(before =~= before + Seq::<char>::empty()); }
        if is(of[i], '*') {
            out.push_str(any);
        } else if is(of[i], '?') {
            out.push_str(one);
        } else if let Some(c) = shown(of[i]) {
            proof! { assert(of@[i as int] != Letter::Plain('*') && of@[i as int] != Letter::Plain('?')); }
            if marks(c) {
                out.push('\\');
                out.push(c);
                proof! { assert(out@ =~= before + seq!['\\', c]); }
            } else {
                out.push(c);
                proof! { assert(out@ =~= before + seq![c]); }
            }
        }
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

// ---- Words
/// How many words the `uax29` tokenizer cuts a text into.
#[verus_spec(r =>
    ensures
        r == uax29(text@).len(),
)]
pub fn count_words(text: &str) -> usize {
    cut_words(Tokenizer::Uax29, &characters(text)).len()
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == text@,
)]
fn characters(text: &str) -> Vec<char> {
    let mut chars: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            chars@ =~= text@.take(iter.index() as int),
    ))]
    for c in text.chars() {
        chars.push(c);
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
    chars
}

/// The words of a text, as that tokenizer cuts it.
#[verus_spec(r =>
    ensures
        r.len() == uax29(text@).len(),
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i])@ == cut_at(text@, uax29(text@))[i],
)]
pub fn own_words(text: &str) -> Vec<String> {
    let chars = characters(text);
    let at = cut_words(Tokenizer::Uax29, &chars);
    let mut out: Vec<String> = Vec::new();
    let mut i = 0;
    proof! {
        assert forall|k: int| 0 <= k < at@.len() implies uax29(text@)[k] == ((#[trigger] at@[k]).0 as nat, at@[k].1 as nat) by {}
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= at.len(),
            out.len() == i,
            chars@ == text@,
            at.len() == uax29(text@).len(),
            forall|k: int| 0 <= k < at@.len() ==> uax29(text@)[k] == ((#[trigger] at@[k]).0 as nat, at@[k].1 as nat),
            forall|k: int| 0 <= k < at@.len() ==> (#[trigger] at@[k]).0 <= at@[k].1 <= chars@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] out[k])@ == text@.subrange(at@[k].0 as int, at@[k].1 as int),
        decreases at.len() - i
    ))]
    while i < at.len() {
        let (from, to) = at[i];
        let mut one = String::new();
        let mut k = from;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= k <= to <= chars.len(),
                one@ =~= chars@.subrange(from as int, k as int),
            decreases to - k
        ))]
        while k < to {
            one.push(chars[k]);
            k += 1;
        }
        out.push(one);
        i += 1;
    }
    out
}

/// The first letter of a character's category, where a letter of a term is one.
#[verus_spec(r =>
    ensures
        r == meaning::in_word(of),
)]
fn in_word(of: Letter) -> bool {
    if is(of, '*') || is(of, '?') {
        return true;
    }
    match shown(of) {
        None => false,
        Some(c) => {
            c == '_' || {
                let (kind, _) = category(c);
                kind == 'L' || kind == 'M' || kind == 'N'
            }
        }
    }
}

/// Whether it is a letter or a mark for certain: a wildcard is none.
#[verus_spec(r =>
    ensures
        r == meaning::is_letter(of),
)]
fn is_letter(of: Letter) -> bool {
    if is(of, '*') || is(of, '?') {
        return false;
    }
    match shown(of) {
        None => false,
        Some(c) => {
            let (kind, _) = category(c);
            kind == 'L' || kind == 'M'
        }
    }
}

/// Whether it is a decimal digit for certain: a wildcard is none.
#[verus_spec(r =>
    ensures
        r == meaning::is_digit(of),
)]
fn is_digit(of: Letter) -> bool {
    if is(of, '*') || is(of, '?') {
        return false;
    }
    match shown(of) {
        None => false,
        Some(c) => {
            let (kind, more) = category(c);
            kind == 'N' && more == 'd'
        }
    }
}

/// Whether a letter of a term is inside a word.
#[verus_spec(r =>
    requires
        i < of.len(),
    ensures
        r == meaning::inside(of@, i as int),
)]
fn inside(of: &[Letter], i: usize) -> bool {
    if in_word(of[i]) {
        return true;
    }
    if i == 0 || i + 1 >= of.len() {
        return false;
    }
    let Some(c) = shown(of[i]) else {
        return false;
    };
    let joins = c == '.' || c == ':' || c == '\'' || c == '’' || c == '·';
    let parts = c == '.' || c == ',' || c == ';' || c == '\'' || c == '’';
    proof! {
        assert(meaning::is_one_of(of@[i as int], seq!['.', ':', '\'', '’', '·']) == joins) by {
            let all = seq!['.', ':', '\'', '’', '·'];
            assert(all[0] == '.' && all[1] == ':' && all[2] == '\'' && all[3] == '’' && all[4] == '·');
        }
        assert(meaning::is_one_of(of@[i as int], seq!['.', ',', ';', '\'', '’']) == parts) by {
            let all = seq!['.', ',', ';', '\'', '’'];
            assert(all[0] == '.' && all[1] == ',' && all[2] == ';' && all[3] == '\'' && all[4] == '’');
        }
    }
    (joins && is_letter(of[i - 1]) && is_letter(of[i + 1]))
        || (parts && is_digit(of[i - 1]) && is_digit(of[i + 1]))
}

/// Puts a letter at the end of the last term, or in one of its own.
#[verus_spec(
    ensures
        terms(final(out)@) == if more && old(out)@.len() > 0 {
            terms(old(out)@).drop_last().push(terms(old(out)@).last().push(one))
        } else {
            terms(old(out)@).push(seq![one])
        },
)]
fn put(out: &mut Vec<Vec<Letter>>, one: Letter, more: bool) {
    proof_decl! { let ghost before = out@; }
    let last = if more { out.pop() } else { None };
    if let Some(mut last) = last {
        proof! {
            assert(before.last() == last);
            assert(out@ =~= before.drop_last());
        }
        last.push(one);
        proof_decl! { let ghost all = last@; }
        out.push(last);
        proof! { assert(terms(out@) =~= terms(before).drop_last().push(all)); }
        return;
    }
    let alone = vec![one];
    proof! { assert(alone@ =~= seq![one]); }
    out.push(alone);
    proof! { assert(terms(out@) =~= terms(before).push(seq![one])); }
}

/// The words of a term, each a pattern.
#[verus_spec(r =>
    ensures
        terms(r@) == meaning::words_of(of@, of@.len()),
)]
fn words(of: &[Letter]) -> Vec<Vec<Letter>> {
    let mut out: Vec<Vec<Letter>> = Vec::new();
    let mut before = false;
    let mut i = 0;
    proof! { assert(terms(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            before == (i > 0 && meaning::inside(of@, i - 1)),
            terms(out@) == meaning::words_of(of@, i as nat),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let here = inside(of, i);
        if here {
            put(&mut out, of[i], before);
        }
        before = here;
        i += 1;
    }
    out
}

/// Whether a term is one word, whole.
#[verus_spec(r =>
    ensures
        r == meaning::one_word(of@),
)]
fn one_word(of: &[Letter]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] meaning::inside(of@, k),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !inside(of, i) {
            return false;
        }
        i += 1;
    }
    i > 0
}

/// Whether each of some terms is.
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < terms(of@).len() ==> meaning::one_word(#[trigger] terms(of@)[i])),
)]
pub fn each_one_word(of: &[Vec<Letter>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> meaning::one_word(#[trigger] terms(of@)[k]),
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !one_word(&of[i]) {
            proof! { assert(!meaning::one_word(terms(of@)[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// A term cut at the spaces it escapes.
#[verus_spec(r =>
    ensures
        terms(r@) == meaning::segments(of@, of@.len()),
)]
pub fn segments(of: &[Letter]) -> Vec<Vec<Letter>> {
    let mut out: Vec<Vec<Letter>> = Vec::new();
    let mut before = false;
    let mut i = 0;
    proof! { assert(terms(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            before == (i > 0 && meaning::shown(of@[i - 1]) != seq![' ']),
            terms(out@) == meaning::segments(of@, i as nat),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let space = match shown(of[i]) {
            Some(c) => c == ' ',
            None => false,
        };
        proof! {
            assert(seq![' '][0] == ' ');
            assert(space == (meaning::shown(of@[i as int]) == seq![' '])) by {
                let all = meaning::shown(of@[i as int]);
                if space { assert(all =~= seq![' ']); }
                if all.len() > 0 { assert(all[0] == all[0]); }
            }
        }
        if !space {
            put(&mut out, of[i], before);
        }
        before = !space;
        i += 1;
    }
    out
}

/// Whether a character of a term is one of a `&&`.
#[verus_spec(r =>
    requires
        i < of.len(),
    ensures
        r == meaning::joins(of@, i as int),
)]
fn joins(of: &[Letter], i: usize) -> bool {
    is(of[i], '&') && ((i > 0 && is(of[i - 1], '&')) || (i + 1 < of.len() && is(of[i + 1], '&')))
}

/// What `&&` stands between in a term.
#[verus_spec(r =>
    ensures
        terms(r@) == meaning::sides(of@, of@.len()),
)]
fn sides(of: &[Letter]) -> Vec<Vec<Letter>> {
    let mut out: Vec<Vec<Letter>> = Vec::new();
    let mut before = false;
    let mut i = 0;
    proof! { assert(terms(out@) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            before == (i > 0 && !meaning::joins(of@, i - 1)),
            terms(out@) == meaning::sides(of@, i as nat),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let here = !joins(of, i);
        if here {
            put(&mut out, of[i], before);
        }
        before = here;
        i += 1;
    }
    out
}

/// The same where a term has `&&` and something for it to stand beside.
#[verus_spec(r =>
    ensures
        r is Some == meaning::has_and(of@),
        r matches Some(sides) ==> terms(sides@) == meaning::sides(of@, of@.len()),
)]
pub fn around_and(of: &[Letter]) -> Option<Vec<Vec<Letter>>> {
    if !twice(of, '&') {
        return None;
    }
    let sides = sides(of);
    proof! { assert(terms(sides@).len() == sides@.len()); }
    if sides.is_empty() { None } else { Some(sides) }
}

/// Whether a side is all between quotes.
#[verus_spec(r =>
    ensures
        r == meaning::quoted(of@),
)]
pub fn quoted(of: &[Letter]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]) is Quoted,
        decreases of.len() - i
    ))]
    while i < of.len() {
        if !matches!(of[i], Letter::Quoted(_)) {
            proof! { assert(!(of@[i as int] is Quoted)); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether the words of a term stand in a row for certain.
#[verus_spec(r =>
    ensures
        r == meaning::settled(of@, phrase),
)]
pub fn settled(of: &[Letter], phrase: bool) -> bool {
    phrase || in_row(of) || count_words(&text(of)) < 2
}

/// Whether a term is words that escaped spaces, or spaces in quotes that group,
/// join: one in each part.
#[verus_spec(r =>
    ensures
        r == meaning::in_row(of@),
)]
pub fn in_row(of: &[Letter]) -> bool {
    let parts = segments(of);
    if parts.len() < 2 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= parts.len(),
            parts.len() >= 2,
            terms(parts@) == meaning::segments(of@, of@.len()),
            forall|k: int| 0 <= k < i ==> uax29(meaning::text_of(#[trigger] terms(parts@)[k])).len() == 1,
        decreases parts.len() - i
    ))]
    while i < parts.len() {
        proof! { assert(terms(parts@)[i as int] == parts@[i as int]@); }
        if count_words(&text(&parts[i])) != 1 {
            proof! { assert(uax29(meaning::text_of(terms(parts@)[i as int])).len() != 1); }
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a term is `*` alone.
#[verus_spec(r =>
    ensures
        r == (of@ == meaning::anything()),
)]
fn anything(of: &[Letter]) -> bool {
    let r = of.len() == 1 && is(of[0], '*');
    proof! {
        if r { assert(of@ =~= meaning::anything()); }
    }
    r
}

/// The words of some terms, without the `*` at either end: what the terms ask for
/// if they are cut at their separators.
#[verus_spec(r =>
    ensures
        terms(r@) == meaning::begun(meaning::ended(meaning::all_words(terms(of@)))),
)]
pub fn cut(of: &[Vec<Letter>]) -> Vec<Vec<Letter>> {
    let mut out: Vec<Vec<Letter>> = Vec::new();
    let mut i = 0;
    proof! {
        assert(terms(out@) =~= Seq::empty());
        assert(terms(of@).take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            terms(out@) == meaning::all_words(terms(of@).take(i as int)),
        decreases of.len() - i
    ))]
    while i < of.len() {
        let mut more = words(&of[i]);
        proof_decl! { let ghost (before, own) = (out@, more@); }
        out.append(&mut more);
        proof! {
            assert(out@ =~= before + own);
            assert(terms(out@) =~= terms(before) + terms(own));
            let now = terms(of@).take(i + 1);
            assert(now.drop_last() =~= terms(of@).take(i as int));
            assert(now.last() == of@[i as int]@);
        }
        i += 1;
    }
    proof! { assert(terms(of@).take(of@.len() as int) =~= terms(of@)); }
    proof_decl! { let ghost all = meaning::ended(terms(out@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            meaning::ended(terms(out@)) == all,
        ensures
            terms(out@) == all,
        decreases out.len()
    ))]
    while !out.is_empty() {
        proof! { assert(terms(out@).last() == out@.last()@); }
        if !anything(&out[out.len() - 1]) {
            break;
        }
        proof! { assert(terms(out@.drop_last()) =~= terms(out@).drop_last()); }
        out.pop();
    }
    proof_decl! { let ghost all = meaning::begun(terms(out@)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            meaning::begun(terms(out@)) == all,
        ensures
            terms(out@) == all,
        decreases out.len()
    ))]
    while !out.is_empty() {
        proof! { assert(terms(out@)[0] == out@[0]@); }
        if !anything(&out[0]) {
            break;
        }
        proof! { assert(terms(out@.remove(0)) =~= terms(out@).skip(1)); }
        out.remove(0);
    }
    out
}
