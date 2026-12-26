//! The words of a text, and whether it has another as a word (specs/mir.md,
//! the `word` operator and "Unicode").

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::breaks::{
    self as formal, base, boundary, ends_line, has_letter_or_digit, indicators, is_letter, joined,
    kind, mid_letter, mid_number, next, no_break, passed_over, uax29, words_from,
};
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{
    ascii_word, cut, has_word, inside, regex_matches, starts, stretch_end, stretches, uncrossed,
    words,
};
use opentide_semantics::unicode::{Property, WordBreak};
#[cfg(verus_keep_ghost)]
use opentide_semantics::unicode::{unicode_digit, unicode_letter, unicode_space};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use opentide_semantics::words::WordPart;
use opentide_semantics::words::{Case, Dialect};

use crate::budget::Budget;
use crate::given::Ended;
#[cfg(verus_keep_ghost)]
use crate::given::is_unanswered;
use crate::matches::every;
#[cfg(verus_keep_ghost)]
use crate::matches::{Found, matched, stands_in};
use crate::matching::starts_at;
use crate::pattern::needed;
#[cfg(verus_keep_ghost)]
use crate::pattern::pattern_of;
use crate::unicode::{has, word_break};

/// How a text is cut into words.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Tokenizer {
    /// Runs of Unicode's letters and digits.
    LettersDigits,
    /// Runs of `A-Z a-z 0-9`.
    Ascii,
    /// Runs of letters, digits and `_`.
    LettersDigitsUnderscore,
    /// Runs of what is no white space.
    NotSpace,
    /// Unicode's word boundaries.
    Uax29,
}

/// What says where the words of a text are.
#[verus_verify]
#[derive(Clone, Copy)]
pub enum Cut<'a> {
    /// A tokenizer the specification defines.
    By(Tokenizer),
    /// The pattern of one word, of a tokenizer the module defines.
    Own(&'a str),
}

verus! {

/// Whether it is the tokenizer of a name, beside those a module defines.
pub open spec fn is_tokenizer(of: Tokenizer, own: Map<Text, Text>, name: Text) -> bool {
    !own.contains_key(name) && name == match of {
        Tokenizer::LettersDigits => "letters_digits"@,
        Tokenizer::Ascii => "ascii"@,
        Tokenizer::LettersDigitsUnderscore => "letters_digits_underscore"@,
        Tokenizer::NotSpace => "not_space"@,
        Tokenizer::Uax29 => "uax29"@,
    }
}

/// Whether it is what a module understands by a tokenizer's name.
pub open spec fn is_cut(of: Cut<'_>, own: Map<Text, Text>, name: Text) -> bool {
    match of {
        Cut::By(of) => is_tokenizer(of, own, name),
        Cut::Own(pattern) => own.contains_key(name) && own[name] == pattern@,
    }
}

/// Which characters its runs are of.
pub open spec fn run_of(of: Tokenizer) -> spec_fn(char) -> bool {
    match of {
        Tokenizer::LettersDigits => |c: char| unicode_letter(c) || unicode_digit(c),
        Tokenizer::Ascii => |c: char| ascii_word(c),
        Tokenizer::LettersDigitsUnderscore => |c: char|
            unicode_letter(c) || unicode_digit(c) || c == '_',
        _ => |c: char| !unicode_space(c),
    }
}

/// The words it cuts a text into.
pub open spec fn cut_by(of: Tokenizer, s: Text) -> Seq<(nat, nat)> {
    if of is Uax29 {
        uax29(s)
    } else {
        stretches(s, run_of(of), 0)
    }
}

/// They are those of its name.
proof fn lemma_cut_by(of: Tokenizer, own: Map<Text, Text>, name: Text, s: Text)
    requires
        is_tokenizer(of, own, name),
    ensures
        words(own, name, s) == cut_by(of, s),
{
    reveal_strlit("letters_digits");
    reveal_strlit("ascii");
    reveal_strlit("letters_digits_underscore");
    reveal_strlit("not_space");
    reveal_strlit("uax29");
    assert("ascii"@[0] != "uax29"@[0]);
}

/// Places in a text, as the definition has them.
pub open spec fn spans_of(of: Seq<(usize, usize)>) -> Seq<(nat, nat)> {
    of.map_values(|w: (usize, usize)| (w.0 as nat, w.1 as nat))
}

/// Whether words stand in a text one behind the other.
pub open spec fn in_line(of: Seq<(usize, usize)>, size: int) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).0 <= of[i].1 <= size
    &&& forall|i: int, j: int|
        0 <= i < j < of.len() ==> (#[trigger] of[i]).1 <= (#[trigger] of[j]).0
}

/// One more word.
proof fn lemma_span_push(of: Seq<(usize, usize)>, w: (usize, usize))
    ensures
        spans_of(of.push(w)) == spans_of(of).push((w.0 as nat, w.1 as nat)),
{
    assert(spans_of(of.push(w)) =~= spans_of(of).push((w.0 as nat, w.1 as nat)));
}

} // verus!

/// Whether a character belongs to a run.
#[verus_spec(r =>
    requires
        !(of is Uax29),
    ensures
        r == run_of(of)(c),
)]
fn runs(of: Tokenizer, c: char) -> bool {
    proof! {
        reveal(unicode_letter);
        reveal(unicode_digit);
        reveal(unicode_space);
    }
    match of {
        Tokenizer::LettersDigits => has(Property::Letter, c) || has(Property::Digit, c),
        Tokenizer::Ascii => matches!(c, 'a'..='z' | 'A'..='Z' | '0'..='9'),
        Tokenizer::LettersDigitsUnderscore => {
            has(Property::Letter, c) || has(Property::Digit, c) || c == '_'
        }
        _ => !has(Property::Space, c),
    }
}

/// Where the longest runs stand.
#[verus_spec(r =>
    requires
        !(of is Uax29),
    ensures
        spans_of(r@) == stretches(s@, run_of(of), 0),
        in_line(r@, s@.len() as int),
)]
fn all_runs(of: Tokenizer, s: &[char]) -> Vec<(usize, usize)> {
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut at: usize = 0;
    proof_decl! { let ghost all = stretches(s@, run_of(of), 0); }
    proof! { assert(spans_of(out@) + all =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            !(of is Uax29),
            at <= s@.len(),
            all == spans_of(out@) + stretches(s@, run_of(of), at as nat),
            in_line(out@, at as int),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        if !runs(of, s[at]) {
            at += 1;
            continue;
        }
        let start = at;
        at += 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                !(of is Uax29),
                start < at <= s@.len(),
                stretch_end(s@, run_of(of), (start + 1) as nat)
                    == stretch_end(s@, run_of(of), at as nat),
            ensures
                at == stretch_end(s@, run_of(of), (start + 1) as nat),
            decreases s@.len() - at,
        ))]
        while at < s.len() {
            if !runs(of, s[at]) {
                break;
            }
            at += 1;
        }
        proof! {
            let rest = stretches(s@, run_of(of), at as nat);
            lemma_span_push(out@, (start, at));
            assert(spans_of(out@) + (seq![(start as nat, at as nat)] + rest)
                =~= spans_of(out@).push((start as nat, at as nat)) + rest);
        }
        out.push((start, at));
    }
    proof! { assert(spans_of(out@) + Seq::empty() =~= spans_of(out@)); }
    out
}

/// `(Newline | CR | LF)`.
#[verus_spec(r =>
    ensures
        r == ends_line(w),
)]
fn is_line(w: WordBreak) -> bool {
    matches!(w, WordBreak::Newline | WordBreak::Cr | WordBreak::Lf)
}

/// `(Extend | Format | ZWJ)`.
#[verus_spec(r =>
    ensures
        r == passed_over(w),
)]
fn is_passed(w: WordBreak) -> bool {
    matches!(w, WordBreak::Extend | WordBreak::Format | WordBreak::Zwj)
}

/// WB5 to WB16 of `left × right`.
#[verus_spec(r =>
    ensures
        r == no_break(before, left, right, after, odd),
)]
fn stay(before: WordBreak, left: WordBreak, right: WordBreak, after: WordBreak, odd: bool) -> bool {
    use WordBreak::{
        ALetter, DoubleQuote, ExtendNumLet, HebrewLetter, Katakana, MidLetter, MidNum, MidNumLet,
        Numeric, RegionalIndicator, SingleQuote,
    };
    match (left, right) {
        (ALetter | HebrewLetter | Numeric, ALetter | HebrewLetter | Numeric)
        | (Katakana, Katakana | ExtendNumLet)
        | (ALetter | HebrewLetter | Numeric | ExtendNumLet, ExtendNumLet)
        | (ExtendNumLet, ALetter | HebrewLetter | Numeric | Katakana)
        | (HebrewLetter, SingleQuote) => true,
        (HebrewLetter, DoubleQuote) => matches!(after, HebrewLetter),
        (DoubleQuote, HebrewLetter) => matches!(before, HebrewLetter),
        (ALetter | HebrewLetter, MidLetter | MidNumLet | SingleQuote) => {
            matches!(after, ALetter | HebrewLetter)
        }
        (MidLetter | MidNumLet | SingleQuote, ALetter | HebrewLetter) => {
            matches!(before, ALetter | HebrewLetter)
        }
        (Numeric, MidNum | MidNumLet | SingleQuote) => matches!(after, Numeric),
        (MidNum | MidNumLet | SingleQuote, Numeric) => matches!(before, Numeric),
        (RegionalIndicator, RegionalIndicator) => odd,
        _ => false,
    }
}

/// The `Word_Break` of each character.
#[verus_spec(r =>
    ensures
        r@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> #[trigger] r@[i] == kind(s@, i),
)]
fn kinds(s: &[char]) -> Vec<WordBreak> {
    let mut out: Vec<WordBreak> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] out@[k] == kind(s@, k),
        decreases s@.len() - i,
    ))]
    while i < s.len() {
        out.push(word_break(s[i]));
        i += 1;
    }
    out
}

/// The `Word_Break` of the first X from a place on.
#[verus_spec(r =>
    requires
        at <= s@.len(),
        all@.len() == s@.len(),
        forall|i: int| 0 <= i < s@.len() ==> #[trigger] all@[i] == kind(s@, i),
    ensures
        r == kind(s@, next(s@, at as int)),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn kind_after(s: &[char], all: &Vec<WordBreak>, at: usize) -> WordBreak {
    let mut i = at;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s@.len() == all@.len(),
            forall|i: int| 0 <= i < s@.len() ==> #[trigger] all@[i] == kind(s@, i),
            next(s@, at as int) == next(s@, i as int),
        decreases s@.len() - i,
    ))]
    while i < all.len() {
        if !is_passed(all[i]) {
            return all[i];
        }
        i += 1;
    }
    WordBreak::Other
}

/// What the rules look back at, from the character behind a place.
#[verus_verify]
struct Behind {
    /// The kind of the X it belongs to.
    left: WordBreak,
    /// The kind of the X before that.
    before: WordBreak,
    /// Whether the regional indicators up to the first are an odd number.
    odd: bool,
}

verus! {

/// Whether it is what stands behind a place.
spec fn is_behind(of: Behind, s: Text, at: int) -> bool {
    let left = base(s, at - 1);
    &&& of.left == kind(s, left)
    &&& of.before == kind(s, base(s, left - 1))
    &&& of.odd == (indicators(s, left) % 2 == 1)
}

/// The X of a character stands at it or before it.
proof fn lemma_base(s: Text, i: int)
    ensures
        base(s, i) <= i,
        0 <= i ==> 0 <= base(s, i),
        i < 0 ==> base(s, i) == i,
    decreases i,
{
    if 0 < i < s.len() && passed_over(kind(s, i)) && !ends_line(kind(s, i - 1)) {
        lemma_base(s, i - 1);
    }
}

} // verus!

/// What stands behind the next place.
#[verus_spec(r =>
    requires
        0 < at < s@.len(),
        here == kind(s@, at as int),
        last == kind(s@, at - 1),
        is_behind(of, s@, at as int),
    ensures
        is_behind(r, s@, at + 1),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads them")
)]
fn step(s: &[char], at: usize, of: Behind, last: WordBreak, here: WordBreak) -> Behind {
    proof! { lemma_base(s@, at - 1); }
    if is_passed(here) && !is_line(last) {
        return of;
    }
    let odd = match here {
        WordBreak::RegionalIndicator => !of.odd,
        _ => false,
    };
    proof! {
        assert(base(s@, at as int) == at);
        let left = base(s@, at - 1);
        assert(0 <= left < at);
        if here is RegionalIndicator {
            assert(indicators(s@, at as int) == 1 + indicators(s@, left));
        }
    }
    Behind {
        left: here,
        before: of.left,
        odd,
    }
}

/// The words between Unicode's boundaries.
#[verus_spec(r =>
    ensures
        spans_of(r@) == uax29(s@),
        in_line(r@, s@.len() as int),
)]
fn by_boundaries(s: &[char]) -> Vec<(usize, usize)> {
    proof! {
        reveal(uax29);
        reveal(unicode_letter);
        reveal(unicode_digit);
    }
    let mut out: Vec<(usize, usize)> = Vec::new();
    if s.is_empty() {
        proof! { assert(spans_of(out@) =~= uax29(s@)); }
        return out;
    }
    let all = kinds(s);
    let mut start: usize = 0;
    let mut at: usize = 1;
    let mut spoken = has(Property::Letter, s[0]) || has(Property::Digit, s[0]);
    let mut behind = Behind {
        left: all[0],
        before: WordBreak::Other,
        odd: matches!(all[0], WordBreak::RegionalIndicator),
    };
    proof! {
        assert(base(s@, 0) == 0 && base(s@, -1) == -1);
        assert(spans_of(out@) + words_from(s@, 0) =~= words_from(s@, 0));
        if spoken {
            assert(has_letter_or_digit(s@, 0, 1)) by {
                assert(unicode_letter(s@[0]) || unicode_digit(s@[0]));
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start < at <= s@.len() == all@.len(),
            forall|i: int| 0 <= i < s@.len() ==> #[trigger] all@[i] == kind(s@, i),
            is_behind(behind, s@, at as int),
            spoken == has_letter_or_digit(s@, start as int, at as int),
            boundary(s@, start + 1) == boundary(s@, at as int),
            uax29(s@) == spans_of(out@) + words_from(s@, start as int),
            in_line(out@, start as int),
        decreases s@.len() - at,
    ))]
    while at < s.len() {
        let (last, here) = (all[at - 1], all[at]);
        let stays = if matches!((last, here), (WordBreak::Cr, WordBreak::Lf)) {
            true
        } else if is_line(last) || is_line(here) {
            false
        } else if matches!((last, here), (WordBreak::WSegSpace, WordBreak::WSegSpace))
            || is_passed(here)
            || (matches!(last, WordBreak::Zwj) && has(Property::Pictographic, s[at]))
        {
            true
        } else {
            let after = kind_after(s, &all, at + 1);
            stay(behind.before, behind.left, here, after, behind.odd)
        };
        proof! { assert(stays == joined(s@, at as int)); }
        proof! {
            reveal(unicode_letter);
            reveal(unicode_digit);
        }
        let speaks = has(Property::Letter, s[at]) || has(Property::Digit, s[at]);
        if !stays {
            proof! { lemma_next_word(s@, out@, start, at); }
            if spoken {
                out.push((start, at));
            }
            start = at;
            spoken = false;
        }
        behind = step(s, at, behind, last, here);
        proof! {
            lemma_one_more(s@, start as int, at as int);
            assert(!stays ==> !has_letter_or_digit(s@, at as int, at as int));
        }
        spoken = spoken || speaks;
        at += 1;
    }
    proof! {
        lemma_next_word(s@, out@, start, at);
        assert(words_from(s@, at as int) =~= Seq::empty());
    }
    if spoken {
        out.push((start, at));
    }
    proof! { assert(spans_of(out@) + words_from(s@, at as int) =~= spans_of(out@)); }
    out
}

verus! {

/// A letter or a digit stands in one place more.
proof fn lemma_one_more(s: Text, start: int, at: int)
    requires
        0 <= start <= at < s.len(),
    ensures
        has_letter_or_digit(s, start, at + 1) == (has_letter_or_digit(s, start, at)
            || unicode_letter(s[at]) || unicode_digit(s[at])),
{
    if has_letter_or_digit(s, start, at) {
        let i = choose|i: int|
            start <= i < at && (unicode_letter(#[trigger] s[i]) || unicode_digit(s[i]));
        assert(start <= i < at + 1 && (unicode_letter(s[i]) || unicode_digit(s[i])));
    }
}

/// The words from one boundary on are the piece up to the next, when it is
/// one, and those behind it.
proof fn lemma_next_word(s: Text, out: Seq<(usize, usize)>, start: usize, at: usize)
    requires
        start < at <= s.len(),
        boundary(s, start + 1) == boundary(s, at as int),
        at == s.len() || !joined(s, at as int),
    ensures
        spans_of(out) + words_from(s, start as int) == spans_of(
            if has_letter_or_digit(s, start as int, at as int) {
                out.push((start, at))
            } else {
                out
            },
        ) + words_from(s, at as int),
{
    let rest = words_from(s, at as int);
    let one = (start as nat, at as nat);
    lemma_span_push(out, (start, at));
    assert(boundary(s, at as int) == at);
    assert(spans_of(out) + (seq![one] + rest) =~= spans_of(out).push(one) + rest);
    assert(spans_of(out) + (Seq::empty() + rest) =~= spans_of(out) + rest);
}

} // verus!

/// Where the words of a text stand.
#[verus_spec(r =>
    ensures
        spans_of(r@) == cut_by(of, s@),
        in_line(r@, s@.len() as int),
)]
pub fn all_words(of: Tokenizer, s: &[char]) -> Vec<(usize, usize)> {
    match of {
        Tokenizer::Uax29 => by_boundaries(s),
        _ => all_runs(of, s),
    }
}

verus! {

/// Whether a match is a word: "successive matches that are not empty".
pub open(crate) spec fn is_kept() -> spec_fn((nat, nat)) -> bool {
    |w: (nat, nat)| w.0 < w.1
}

/// Where matches stand.
pub open(crate) spec fn places(of: Seq<Found>) -> Seq<(nat, nat)> {
    of.map_values(|x: Found| (x.start as nat, x.end.at as nat))
}

/// The words of a tokenizer that a module defines.
proof fn lemma_own(of: Seq<Found>, own: Map<Text, Text>, name: Text, s: Text)
    requires
        own.contains_key(name),
        regex_matches(
            Dialect::Pcre,
            own[name],
            Seq::empty(),
            Case::Exact,
            Asks::Every,
            s,
        ) matches Some(m) && exists|names: Seq<(Text, nat)>| m == #[trigger] matched(of, s, names),
    ensures
        words(own, name, s) == places(of).filter(is_kept()),
{
    let m = regex_matches(Dialect::Pcre, own[name], Seq::empty(), Case::Exact, Asks::Every, s)->0;
    let at = m.map_values(|m: opentide_semantics::text::Match| (m.start, m.end));
    assert(at =~= places(of));
    let keep = |w: (nat, nat)| w.0 < w.1;
    assert(words(own, name, s) == at.filter(keep));
    lemma_filter_same(at, keep, is_kept());
}

/// Two filters that let the same pass leave the same.
proof fn lemma_filter_same(
    of: Seq<(nat, nat)>,
    a: spec_fn((nat, nat)) -> bool,
    b: spec_fn((nat, nat)) -> bool,
)
    requires
        forall|w: (nat, nat)| #[trigger] a(w) == b(w),
    ensures
        of.filter(a) == of.filter(b),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        lemma_filter_same(of.drop_last(), a, b);
        assert(a(of.last()) == b(of.last()));
    }
}

/// One more match.
proof fn lemma_one_place(of: Seq<Found>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        places(of.take(i + 1)).filter(is_kept()) == {
            let w = (of[i].start as nat, of[i].end.at as nat);
            let before = places(of.take(i)).filter(is_kept());
            if w.0 < w.1 {
                before.push(w)
            } else {
                before
            }
        },
{
    reveal(Seq::filter);
    let all = places(of.take(i + 1));
    assert(all.drop_last() =~= places(of.take(i)));
    assert(all.last() == (of[i].start as nat, of[i].end.at as nat));
}

} // verus!

/// The words of a pattern of one word.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => in_line(r@, s@.len() as int) && forall|own: Map<Text, Text>, name: Text|
                own.contains_key(name) && own[name] == pattern@ ==> spans_of(r@)
                    == #[trigger] words(own, name, s@),
            Err(why) => is_unanswered(why),
        },
)]
fn own_words(pattern: &str, s: &[char], budget: &Budget) -> Result<Vec<(usize, usize)>, Ended> {
    let of = needed(Dialect::Pcre, pattern, "", Case::Exact, Asks::Every, budget)?;
    let found = every(Dialect::Pcre, &of, s, false, budget)?;
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    proof! {
        reveal(Seq::filter);
        assert(places(found@.take(0)) =~= Seq::empty());
        assert(spans_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= found@.len(),
            crate::matches::in_line(found@, s@, of.groups),
            in_line(out@, s@.len() as int),
            forall|k: int, j: int| 0 <= k < out@.len() && i <= j < found@.len()
                ==> (#[trigger] out@[k]).1 <= (#[trigger] found@[j]).start,
            spans_of(out@) == places(found@.take(i as int)).filter(is_kept()),
        decreases found@.len() - i,
    ))]
    while i < found.len() {
        let (start, end) = (found[i].start, found[i].end.at);
        proof! {
            assert(stands_in(found@[i as int], s@, of.groups));
            lemma_one_place(found@, i as int);
            lemma_span_push(out@, (start, end));
        }
        if start < end {
            out.push((start, end));
        }
        i += 1;
    }
    proof! {
        reveal_strlit("");
        assert(""@ =~= Seq::empty());
        assert(found@.take(i as int) =~= found@);
        reveal(regex_matches);
        let names = pattern_of(of).names;
        assert forall|own: Map<Text, Text>, name: Text|
            own.contains_key(name) && own[name] == pattern@ implies spans_of(out@)
                == #[trigger] words(own, name, s@) by {
            let m = regex_matches(Dialect::Pcre, own[name], Seq::empty(), Case::Exact, Asks::Every, s@);
            assert(m->0 =~= matched(found@, s@, names));
            lemma_own(found@, own, name, s@);
        }
    }
    Ok(out)
}

/// Where the words of a text stand, however they are defined.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => in_line(r@, s@.len() as int) && forall|own: Map<Text, Text>, name: Text|
                #[trigger] is_cut(of, own, name) ==> spans_of(r@) == words(own, name, s@),
            Err(why) => of is Own && is_unanswered(why),
        },
)]
fn words_of(of: Cut<'_>, s: &[char], budget: &Budget) -> Result<Vec<(usize, usize)>, Ended> {
    match of {
        Cut::By(by) => {
            proof! {
                assert forall|own: Map<Text, Text>, name: Text| #[trigger] is_cut(of, own, name)
                    implies words(own, name, s@) == cut_by(by, s@) by {
                    lemma_cut_by(by, own, name, s@);
                }
            }
            Ok(all_words(by, s))
        }
        Cut::Own(pattern) => own_words(pattern, s, budget),
    }
}

/// Whether two parts of texts are the same.
#[verus_spec(r =>
    requires
        a.0 <= a.1 <= s@.len(),
        b.0 <= b.1 <= v@.len(),
    ensures
        r == (s@.subrange(a.0 as int, a.1 as int) == v@.subrange(b.0 as int, b.1 as int)),
)]
fn same_part(s: &[char], a: (usize, usize), v: &[char], b: (usize, usize)) -> bool {
    proof_decl! {
        let ghost one = s@.subrange(a.0 as int, a.1 as int);
        let ghost other = v@.subrange(b.0 as int, b.1 as int);
    }
    let size = a.1 - a.0;
    if size != b.1 - b.0 {
        proof! { assert(one.len() != other.len()); }
        return false;
    }
    let mut at: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= size,
            size == a.1 - a.0,
            size == b.1 - b.0,
            a.0 <= a.1 <= s@.len(),
            b.0 <= b.1 <= v@.len(),
            one == s@.subrange(a.0 as int, a.1 as int),
            other == v@.subrange(b.0 as int, b.1 as int),
            forall|k: int| 0 <= k < at ==> one[k] == other[k],
        decreases size - at,
    ))]
    while at < size {
        if s[a.0 + at] != v[b.0 + at] {
            proof! { assert(one[at as int] != other[at as int]); }
            return false;
        }
        at += 1;
    }
    proof! { assert(one =~= other); }
    true
}

verus! {

/// The words of a text themselves.
spec fn said(s: Text, of: Seq<(usize, usize)>) -> Seq<Text> {
    cut(s, spans_of(of))
}

/// One of them.
proof fn lemma_said(s: Text, of: Seq<(usize, usize)>, i: int)
    requires
        0 <= i < of.len(),
    ensures
        said(s, of).len() == of.len(),
        said(s, of)[i] == s.subrange(of[i].0 as int, of[i].1 as int),
{
}

} // verus!

/// Whether the words of one text stand in another's in a row, from the one
/// with this number on.
#[verus_spec(r =>
    requires
        from + want@.len() <= have@.len(),
        in_line(have@, s@.len() as int),
        in_line(want@, v@.len() as int),
    ensures
        r == (said(s@, have@).subrange(from as int, from + want@.len()) == said(v@, want@)),
)]
fn in_a_row(
    s: &[char],
    have: &Vec<(usize, usize)>,
    v: &[char],
    want: &Vec<(usize, usize)>,
    from: usize,
) -> bool {
    let mut i: usize = 0;
    proof_decl! {
        let ghost part = said(s@, have@).subrange(from as int, from + want@.len());
        let ghost asked = said(v@, want@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= want@.len(),
            from + want@.len() <= have@.len(),
            in_line(have@, s@.len() as int),
            in_line(want@, v@.len() as int),
            part == said(s@, have@).subrange(from as int, from + want@.len()),
            asked == said(v@, want@),
            part.len() == want@.len(),
            asked.len() == want@.len(),
            forall|k: int| 0 <= k < i ==> part[k] == asked[k],
        decreases want@.len() - i,
    ))]
    while i < want.len() {
        proof! {
            lemma_said(s@, have@, from + i);
            lemma_said(v@, want@, i as int);
            assert(part[i as int] == said(s@, have@)[from + i]);
            assert(have@.len() == have.len());
        }
        if !same_part(s, have[from + i], v, want[i]) {
            return false;
        }
        i += 1;
    }
    proof! { assert(part =~= asked); }
    true
}

/// "The value's words stand in a row, whatever separates them."
#[verus_spec(r =>
    requires
        want@.len() > 0,
        in_line(have@, s@.len() as int),
        in_line(want@, v@.len() as int),
    ensures
        r == exists|i: int| 0 <= i <= said(s@, have@).len() - said(v@, want@).len()
            && #[trigger] said(s@, have@).subrange(i, i + said(v@, want@).len())
                == said(v@, want@),
)]
fn has_phrase(
    s: &[char],
    have: &Vec<(usize, usize)>,
    v: &[char],
    want: &Vec<(usize, usize)>,
) -> bool {
    if want.len() > have.len() {
        return false;
    }
    let last = have.len() - want.len();
    let mut i: usize = 0;
    proof! {
        assert(said(s@, have@).len() == have@.len());
        assert(said(v@, want@).len() == want@.len());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            last == have@.len() - want@.len(),
            i <= last + 1,
            last < usize::MAX,
            want@.len() > 0,
            said(s@, have@).len() == have@.len(),
            said(v@, want@).len() == want@.len(),
            in_line(have@, s@.len() as int),
            in_line(want@, v@.len() as int),
            forall|k: int| 0 <= k < i ==> #[trigger] said(s@, have@).subrange(k, k + want@.len())
                != said(v@, want@),
        decreases last + 1 - i,
    ))]
    while i <= last {
        if in_a_row(s, have, v, want, i) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a word of one text is one of another's.
#[verus_spec(r =>
    requires
        in_line(have@, s@.len() as int),
        w.0 <= w.1 <= v@.len(),
    ensures
        r == said(s@, have@).contains(v@.subrange(w.0 as int, w.1 as int)),
)]
fn has_one(s: &[char], have: &Vec<(usize, usize)>, v: &[char], w: (usize, usize)) -> bool {
    let mut i: usize = 0;
    proof! { assert(said(s@, have@).len() == have@.len()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= have@.len(),
            in_line(have@, s@.len() as int),
            w.0 <= w.1 <= v@.len(),
            said(s@, have@).len() == have@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] said(s@, have@)[k]
                != v@.subrange(w.0 as int, w.1 as int),
        decreases have@.len() - i,
    ))]
    while i < have.len() {
        proof! { lemma_said(s@, have@, i as int); }
        if same_part(s, have[i], v, w) {
            return true;
        }
        i += 1;
    }
    false
}

/// "They all occur, in any order."
#[verus_spec(r =>
    requires
        in_line(have@, s@.len() as int),
        in_line(want@, v@.len() as int),
    ensures
        r == forall|i: int| 0 <= i < said(v@, want@).len()
            ==> said(s@, have@).contains(#[trigger] said(v@, want@)[i]),
)]
fn has_each(
    s: &[char],
    have: &Vec<(usize, usize)>,
    v: &[char],
    want: &Vec<(usize, usize)>,
) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= want@.len(),
            in_line(have@, s@.len() as int),
            in_line(want@, v@.len() as int),
            forall|k: int| 0 <= k < i ==> said(s@, have@).contains(#[trigger] said(v@, want@)[k]),
        decreases want@.len() - i,
    ))]
    while i < want.len() {
        proof! { lemma_said(v@, want@, i as int); }
        if !has_one(s, have, v, want[i]) {
            return false;
        }
        i += 1;
    }
    true
}

verus! {

/// What a filter leaves of some words of which only those in the middle pass.
proof fn lemma_middle(all: Seq<(nat, nat)>, from: int, to: int, keep: spec_fn((nat, nat)) -> bool)
    requires
        0 <= from <= to <= all.len(),
        forall|i: int| 0 <= i < all.len() ==> keep(#[trigger] all[i]) == (from <= i < to),
    ensures
        all.filter(keep) == all.subrange(from, to),
{
    let (a, b, c) = (all.take(from), all.subrange(from, to), all.skip(to));
    assert forall|i: int| 0 <= i < a.len() implies !keep(#[trigger] a[i]) by {
        assert(!keep(all[i]));
    }
    assert forall|i: int| 0 <= i < b.len() implies keep(#[trigger] b[i]) by {
        assert(keep(all[from + i]));
    }
    assert forall|i: int| 0 <= i < c.len() implies !keep(#[trigger] c[i]) by {
        assert(!keep(all[to + i]));
    }
    lemma_filter_none(a, keep);
    lemma_filter_none(c, keep);
    lemma_filter_all(b, keep);
    assert(a + b + c =~= all);
    Seq::filter_distributes_over_add(a + b, c, keep);
    Seq::filter_distributes_over_add(a, b, keep);
    assert(all.filter(keep) =~= b);
}

/// The words that begin before a place are not inside two places from it on,
/// and those that end behind them aren't either.
proof fn lemma_inside(of: Seq<(usize, usize)>, size: int, from: int, to: int, start: nat, end: nat)
    requires
        in_line(of, size),
        0 <= from <= to <= of.len(),
        forall|i: int| 0 <= i < from ==> (#[trigger] of[i]).0 < start,
        forall|i: int| from <= i < to ==> start <= (#[trigger] of[i]).0 && of[i].1 <= end,
        to < of.len() ==> of[to].1 > end,
    ensures
        inside(spans_of(of), start, end) == spans_of(of.subrange(from, to)).map_values(
            |w: (nat, nat)| (w.0 - start, w.1 - start),
        ),
{
    let all = spans_of(of);
    let keep = |w: (nat, nat)| start <= w.0 && w.1 <= end;
    assert forall|i: int| 0 <= i < all.len() implies keep(#[trigger] all[i]) == (from <= i
        < to) by {
        assert(all[i] == (of[i].0 as nat, of[i].1 as nat));
        if i > to {
            assert(of[to].1 <= of[i].0);
        }
    }
    lemma_middle(all, from, to, keep);
    assert(all.subrange(from, to) =~= spans_of(of.subrange(from, to)));
}

/// A filter that nothing passes.
proof fn lemma_filter_none(of: Seq<(nat, nat)>, keep: spec_fn((nat, nat)) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == Seq::<(nat, nat)>::empty(),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(!keep(of.last()));
        lemma_filter_none(of.drop_last(), keep);
    }
}

/// And one that everything passes.
proof fn lemma_filter_all(of: Seq<(nat, nat)>, keep: spec_fn((nat, nat)) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        assert(keep(of.last()));
        lemma_filter_all(of.drop_last(), keep);
        assert(of.drop_last().push(of.last()) =~= of);
    }
}

} // verus!

/// Whether a text is cut between two places into the same words as a value
/// alone. The words before `from` are those that begin before the first.
#[verus_spec(r =>
    requires
        in_line(have@, size as int),
        from <= have@.len(),
        forall|i: int| 0 <= i < from ==> (#[trigger] have@[i]).0 < start,
        from < have@.len() ==> start <= have@[from as int].0,
        start <= end <= size,
        in_line(want@, end - start),
    ensures
        r == (inside(spans_of(have@), start as nat, end as nat) == spans_of(want@).map_values(
            |w: (nat, nat)| (w.0 as int, w.1 as int))),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "the contract reads it")
)]
fn cut_alike(
    have: &Vec<(usize, usize)>,
    size: usize,
    from: usize,
    start: usize,
    end: usize,
    want: &Vec<(usize, usize)>,
) -> bool {
    proof_decl! {
        let ghost shift = |w: (nat, nat)| (w.0 - start, w.1 - start);
        let ghost asked = spans_of(want@).map_values(|w: (nat, nat)| (w.0 as int, w.1 as int));
    }
    let mut to = from;
    let mut same = true;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            in_line(have@, size as int),
            in_line(want@, end - start),
            start <= end <= size,
            from <= to <= have@.len(),
            from < have@.len() ==> start <= have@[from as int].0,
            forall|i: int| from <= i < to ==> start <= (#[trigger] have@[i]).0 && have@[i].1 <= end,
            same == (to - from <= want@.len() && forall|i: int| 0 <= i < to - from
                ==> #[trigger] have@[from + i].0 == want@[i].0 + start
                    && have@[from + i].1 == want@[i].1 + start),
        ensures
            to < have@.len() ==> have@[to as int].1 > end,
        decreases have@.len() - to,
    ))]
    while to < have.len() {
        let w = have[to];
        if w.1 > end {
            break;
        }
        proof! {
            if from < to {
                assert(have@[from as int].1 <= have@[to as int].0);
            }
        }
        let i = to - from;
        let here = i < want.len() && w.0 - start == want[i].0 && w.1 - start == want[i].1;
        proof! {
            if here {
                assert(have@[from + i].0 == want@[i as int].0 + start);
            } else if i < want@.len() {
                assert(have@[from + i] == w);
            }
        }
        same = same && here;
        to += 1;
    }
    let r = same && to - from == want.len();
    proof! {
        lemma_inside(have@, size as int, from as int, to as int, start as nat, end as nat);
        let found = inside(spans_of(have@), start as nat, end as nat);
        let part = have@.subrange(from as int, to as int);
        assert(found == spans_of(part).map_values(shift));
        assert(found.len() == to - from);
        assert forall|i: int| 0 <= i < to - from implies #[trigger] found[i] == (
            have@[from + i].0 - start, have@[from + i].1 - start) by {
            assert(part[i] == have@[from + i]);
        }
        if r {
            assert forall|i: int| 0 <= i < found.len() implies found[i] == asked[i] by {
                assert(have@[from + i].0 == want@[i].0 + start);
            }
            assert(found =~= asked);
        } else if found == asked {
            assert(asked.len() == want@.len());
            assert forall|i: int| 0 <= i < to - from implies #[trigger] have@[from + i].0
                == want@[i].0 + start && have@[from + i].1 == want@[i].1 + start by {
                assert(found[i] == asked[i]);
            }
        }
    }
    r
}

verus! {

/// Whether the words of a text and of a value allow the value to stand between
/// two places.
pub open(crate) spec fn stands(
    part: WordPart,
    have: Seq<(nat, nat)>,
    want: Seq<(nat, nat)>,
    at: nat,
    end: nat,
) -> bool {
    &&& part is Suffix || uncrossed(have, at)
    &&& part is Prefix || uncrossed(have, end)
    &&& part is Whole ==> inside(have, at, end) == want.map_values(
        |w: (nat, nat)| (w.0 as int, w.1 as int),
    )
}

/// Only the last word that begins before a place can cross it.
proof fn lemma_crossed_start(of: Seq<(usize, usize)>, size: int, from: int, place: nat)
    requires
        in_line(of, size),
        0 <= from <= of.len(),
        forall|i: int| 0 <= i < from ==> (#[trigger] of[i]).0 < place,
        from < of.len() ==> place <= of[from].0,
    ensures
        uncrossed(spans_of(of), place) == (from == 0 || of[from - 1].1 <= place),
{
    let all = spans_of(of);
    assert forall|i: int| 0 <= i < all.len() && i != from - 1 implies !((#[trigger] all[i]).0
        < place && place < all[i].1) by {
        if i < from - 1 {
            assert(of[i].1 <= of[from - 1].0);
        } else if i > from {
            assert(of[from].1 <= of[i].0);
        }
    }
    if from > 0 {
        assert(all[from - 1] == (of[from - 1].0 as nat, of[from - 1].1 as nat));
    }
}

/// Only the first word that ends behind a place can.
proof fn lemma_crossed_end(of: Seq<(usize, usize)>, size: int, to: int, place: nat)
    requires
        in_line(of, size),
        0 <= to <= of.len(),
        forall|i: int| 0 <= i < to ==> (#[trigger] of[i]).1 <= place,
        to < of.len() ==> place < of[to].1,
    ensures
        uncrossed(spans_of(of), place) == (to == of.len() || place <= of[to].0),
{
    let all = spans_of(of);
    assert forall|i: int| 0 <= i < all.len() && i != to implies !((#[trigger] all[i]).0 < place
        && place < all[i].1) by {
        if i < to {
            assert(of[i].1 <= place);
        } else {
            assert(of[to].1 <= of[i].0);
        }
    }
    if to < of.len() {
        assert(all[to] == (of[to].0 as nat, of[to].1 as nat));
    }
}

} // verus!

/// The first word that does not begin before a place, from one on that does.
#[verus_spec(r =>
    requires
        from <= have@.len(),
        forall|i: int| 0 <= i < from ==> (#[trigger] have@[i]).0 < place,
    ensures
        r <= have@.len(),
        forall|i: int| 0 <= i < r ==> (#[trigger] have@[i]).0 < place,
        r < have@.len() ==> place <= have@[r as int].0,
)]
fn first_from(have: &Vec<(usize, usize)>, from: usize, place: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= have@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] have@[k]).0 < place,
        decreases have@.len() - i,
    ))]
    while i < have.len() {
        if have[i].0 >= place {
            return i;
        }
        i += 1;
    }
    i
}

/// The first word that ends behind a place.
#[verus_spec(r =>
    requires
        from <= have@.len(),
        forall|i: int| 0 <= i < from ==> (#[trigger] have@[i]).1 <= place,
    ensures
        r <= have@.len(),
        forall|i: int| 0 <= i < r ==> (#[trigger] have@[i]).1 <= place,
        r < have@.len() ==> place < have@[r as int].1,
)]
fn first_past(have: &Vec<(usize, usize)>, from: usize, place: usize) -> usize {
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= have@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] have@[k]).1 <= place,
        decreases have@.len() - i,
    ))]
    while i < have.len() {
        if have[i].1 > place {
            return i;
        }
        i += 1;
    }
    i
}

/// "The value occurs as written […], no word of the text crosses either of its
/// ends, and the text is cut there into the same words as the value alone."
#[verus_spec(r =>
    requires
        part is Whole || part is Prefix || part is Suffix,
        v@.len() > 0,
        in_line(have@, s@.len() as int),
        in_line(want@, v@.len() as int),
    ensures
        r == exists|at: int| 0 <= at <= s@.len() - v@.len() && #[trigger] starts(s@.skip(at), v@)
            && stands(part, spans_of(have@), spans_of(want@), at as nat, (at + v@.len()) as nat),
)]
fn has_written(
    part: WordPart,
    s: &[char],
    have: &Vec<(usize, usize)>,
    v: &[char],
    want: &Vec<(usize, usize)>,
) -> bool {
    if v.len() > s.len() {
        return false;
    }
    let size = s.len();
    let last = size - v.len();
    let mut at: usize = 0;
    // The first word that does not begin before the place, and the first that
    // ends behind its end.
    let mut from: usize = 0;
    let mut to: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            part is Whole || part is Prefix || part is Suffix,
            v@.len() > 0,
            size == s@.len(),
            last == size - v@.len(),
            at <= last + 1,
            in_line(have@, s@.len() as int),
            in_line(want@, v@.len() as int),
            from <= have@.len(),
            to <= have@.len(),
            forall|i: int| 0 <= i < from ==> (#[trigger] have@[i]).0 < at,
            forall|i: int| 0 <= i < to ==> (#[trigger] have@[i]).1 <= at + v@.len(),
            forall|k: int| 0 <= k < at && #[trigger] starts(s@.skip(k), v@) ==> !stands(
                part, spans_of(have@), spans_of(want@), k as nat, (k + v@.len()) as nat),
        decreases last + 1 - at,
    ))]
    while at <= last {
        let end = at + v.len();
        from = first_from(have, from, at);
        to = first_past(have, to, end);
        if starts_at(s, at, v) {
            // The word before `from` is the one that could cross the start.
            let start_ok = from == 0 || have[from - 1].1 <= at;
            let end_ok = to == have.len() || have[to].0 >= end;
            proof! {
                lemma_crossed_start(have@, s@.len() as int, from as int, at as nat);
                lemma_crossed_end(have@, s@.len() as int, to as int, end as nat);
            }
            let fits = match part {
                WordPart::Prefix => start_ok,
                WordPart::Suffix => end_ok,
                _ => start_ok && end_ok && cut_alike(have, size, from, at, end, want),
            };
            if fits {
                return true;
            }
        }
        at += 1;
    }
    false
}

/// "`part` of the value occurs in the text, both cut into words by
/// `tokenizer`."
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => forall|own: Map<Text, Text>, name: Text| #[trigger] is_cut(of, own, name)
                ==> r == has_word(own, name, part, s@, v@),
            Err(why) => of is Own && is_unanswered(why),
        },
)]
pub(crate) fn has_as_word(
    of: Cut<'_>,
    part: WordPart,
    s: &[char],
    v: &[char],
    budget: &Budget,
) -> Result<bool, Ended> {
    let (have, want) = (words_of(of, s, budget)?, words_of(of, v, budget)?);
    let r = match part {
        WordPart::Phrase => !want.is_empty() && has_phrase(s, &have, v, &want),
        WordPart::AllWords => !want.is_empty() && has_each(s, &have, v, &want),
        _ => !v.is_empty() && has_written(part, s, &have, v, &want),
    };
    proof! {
        assert forall|own: Map<Text, Text>, name: Text| #[trigger] is_cut(of, own, name)
            implies r == has_word(own, name, part, s@, v@) by {
            assert(spans_of(want@).len() == want@.len());
            assert(words(own, name, s@) == spans_of(have@));
            assert(words(own, name, v@) == spans_of(want@));
            let (said_s, said_v) = (said(s@, have@), said(v@, want@));
            assert(said_v.len() == want@.len());
            match part {
                WordPart::Phrase => {
                    assert(r == has_word(own, name, part, s@, v@));
                },
                WordPart::AllWords => {
                    assert(r == has_word(own, name, part, s@, v@));
                },
                _ => {
                    lemma_written(part, s@, spans_of(have@), v@, spans_of(want@));
                    assert(r == has_word(own, name, part, s@, v@));
                },
            }
        }
    }
    Ok(r)
}

verus! {

/// [`stands`] is what the definition writes out.
proof fn lemma_written(
    part: WordPart,
    s: Text,
    have: Seq<(nat, nat)>,
    v: Text,
    want: Seq<(nat, nat)>,
)
    ensures
        (exists|at: int|
            0 <= at <= s.len() - v.len() && #[trigger] starts(s.skip(at), v) && {
                let end = (at + v.len()) as nat;
                &&& part is Suffix || uncrossed(have, at as nat)
                &&& part is Prefix || uncrossed(have, end)
                &&& part is Whole ==> inside(have, at as nat, end) == want.map_values(
                    |w: (nat, nat)| (w.0 as int, w.1 as int),
                )
            }) == (exists|at: int|
            0 <= at <= s.len() - v.len() && #[trigger] starts(s.skip(at), v) && stands(
                part,
                have,
                want,
                at as nat,
                (at + v.len()) as nat,
            )),
{
}

} // verus!
