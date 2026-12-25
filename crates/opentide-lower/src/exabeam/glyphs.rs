//! A value as the query writes it: its quotes, its characters, and which of them
//! are wildcards.
//!
//! What is proved: each function gives what `meaning` calls by the same name, for
//! every text, and a pattern of a module asks for what its characters say.

#[cfg(verus_keep_ghost)]
use opentide_semantics::text::pieces;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{Case, Wildcards};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;

/// One character of a value.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Glyph {
    /// Itself.
    Plain(char),
    /// `*` or `?` with no backslash.
    Wild(char),
}

/// A value as the query writes it, and what is read of it once.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Scalar {
    /// As the query writes it.
    pub token: String,
    /// Whether it has quotes.
    pub quoted: bool,
    /// What is between them.
    pub body: String,
    /// The characters of that.
    pub glyphs: Vec<Glyph>,
    /// The text they are.
    pub text: String,
}

verus! {

impl Scalar {
    /// Whether it has what `meaning` reads of the token.
    pub open spec fn reads(self) -> bool {
        &&& self.quoted == meaning::quoted(self.token@)
        &&& self.body@ == meaning::body(self.token@)
        &&& self.glyphs@ == meaning::glyphs(self.body@)
        &&& self.text@ == meaning::literal(self.glyphs@)
    }
}

/// The text of a value that there may be.
pub open spec fn text_in(of: Option<String>) -> Option<Text> {
    match of {
        Some(of) => Some(of@),
        None => None,
    }
}

/// What a module's pattern asks for is what these characters do.
pub open spec fn writes(pattern: Text, of: Seq<Glyph>) -> bool {
    forall|case: Case| #[trigger]
        pieces(pattern, Wildcards::StarMark, case) == of.map_values(
            |g: Glyph| meaning::piece(g, case),
        )
}

/// Every wildcard is one of the two.
pub open spec fn proper(of: Seq<Glyph>) -> bool {
    forall|i: int|
        0 <= i < of.len() ==> ((#[trigger] of[i]) matches Glyph::Wild(c) ==> c == '*' || c == '?')
}

/// How a module's pattern writes one: a wildcard as it is, and a character that
/// would be read as one behind a `\`.
pub open spec fn as_glob(of: Glyph) -> Text {
    match of {
        Glyph::Wild(c) => seq![c],
        Glyph::Plain(c) => if c == '*' || c == '?' || c == '\\' {
            seq!['\\', c]
        } else {
            seq![c]
        },
    }
}

/// A whole value so.
pub open spec fn glob_of(of: Seq<Glyph>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        glob_of(of.drop_last()) + as_glob(of.last())
    }
}

/// The definition reads such a pattern as what the characters ask for, whatever
/// follows it.
pub proof fn lemma_glob(of: Seq<Glyph>, rest: Text, case: Case)
    requires
        proper(of),
    ensures
        pieces(glob_of(of) + rest, Wildcards::StarMark, case) =~= of.map_values(
            |g: Glyph| meaning::piece(g, case),
        ) + pieces(rest, Wildcards::StarMark, case),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(glob_of(of) + rest =~= rest);
    } else {
        let last = of.last();
        let own = as_glob(last);
        let front = of.drop_last();
        assert(proper(front)) by {
            assert forall|i: int| 0 <= i < front.len() implies ((#[trigger] front[i]) matches Glyph::Wild(c)
                ==> c == '*' || c == '?') by {
                assert(front[i] == of[i]);
            }
        }
        assert(last == of[of.len() - 1]);
        lemma_glob(front, own + rest, case);
        assert(glob_of(of) + rest =~= glob_of(front) + (own + rest));
        let all = own + rest;
        if own.len() == 1 {
            assert(all[0] == own[0]);
            assert(all.skip(1) =~= rest);
        } else {
            assert(all[0] == own[0] && all[1] == own[1]);
            assert(all.skip(2) =~= rest);
        }
        assert(pieces(all, Wildcards::StarMark, case) =~= seq![meaning::piece(last, case)] + pieces(
            rest,
            Wildcards::StarMark,
            case,
        ));
        assert(of.map_values(|g: Glyph| meaning::piece(g, case)) =~= front.map_values(
            |g: Glyph| meaning::piece(g, case),
        ) + seq![meaning::piece(last, case)]);
    }
}

/// So the pattern by itself asks for what they say, in every case.
pub proof fn lemma_writes(of: Seq<Glyph>)
    requires
        proper(of),
    ensures
        writes(glob_of(of), of),
{
    assert forall|case: Case| #[trigger]
        pieces(glob_of(of), Wildcards::StarMark, case) == of.map_values(
            |g: Glyph| meaning::piece(g, case),
        ) by {
        lemma_glob(of, Seq::empty(), case);
        assert(glob_of(of) + Seq::<char>::empty() =~= glob_of(of));
        assert(pieces(Seq::<char>::empty(), Wildcards::StarMark, case) =~= Seq::empty());
        assert(pieces(glob_of(of), Wildcards::StarMark, case) =~= of.map_values(
            |g: Glyph| meaning::piece(g, case),
        ));
    }
}

} // verus!

/// The characters of a text.
#[verus_spec(r => ensures r@ == of@)]
pub(super) fn characters(of: &str) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == of@,
            out@ =~= of@.take(iter.index() as int),
    ))]
    for c in of.chars() {
        out.push(c);
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// The text of some characters.
#[verus_spec(r => ensures r@ == of@)]
pub(super) fn string(of: &[char]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ =~= of@.take(i as int),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        out.push(of[i]);
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// The characters from here to there.
#[verus_spec(r =>
    requires
        from <= to <= of@.len(),
    ensures
        r@ == of@.subrange(from as int, to as int),
)]
pub(super) fn part(of: &[char], from: usize, to: usize) -> Vec<char> {
    let mut out: Vec<char> = Vec::new();
    let mut i = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= i <= to <= of@.len(),
            out@ =~= of@.subrange(from as int, i as int),
        decreases to - i
    ))]
    while i < to {
        out.push(of[i]);
        i += 1;
    }
    out
}

/// A letter from A to Z as the one from a to z.
#[verus_spec(r => ensures r == opentide_semantics::text::ascii_lower(c))]
#[expect(
    clippy::cast_possible_truncation,
    reason = "a small letter is one byte, which is proved"
)]
fn small_letter(c: char) -> char {
    if c.is_ascii_uppercase() {
        (c as u32 + 32) as u8 as char
    } else {
        c
    }
}

/// Whether a character parts words.
#[verus_spec(r => ensures r == meaning::special(c))]
fn special(c: char) -> bool {
    c as u32 <= 127 && !c.is_ascii_alphanumeric()
}

/// A name in lower case.
#[verus_spec(r => ensures r@ == meaning::lower(of@))]
pub fn lower(of: &str) -> String {
    let all = characters(of);
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            out@ =~= meaning::lower(of@.take(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        out.push(small_letter(all[i]));
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// Whether a text is another in any case; the other is in lower case.
#[verus_spec(r => ensures r == (meaning::lower(of@) == small@))]
pub fn is(of: &str, small: &str) -> bool {
    same(&lower(of), small)
}

/// Whether two texts are the same.
#[verus_spec(r => ensures r == (a@ == b@))]
pub fn same(a: &str, b: &str) -> bool {
    a == b
}

/// Whether a text begins with another.
#[verus_spec(r => ensures r == meaning::starts(of@, with@))]
pub fn starts(of: &str, with: &str) -> bool {
    let (all, own) = (characters(of), characters(with));
    if all.len() < own.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            own@ == with@,
            own@.len() <= all@.len(),
            i <= own@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] own@[k] == all@[k],
        decreases own@.len() - i
    ))]
    while i < own.len() {
        if all[i] != own[i] {
            proof! { assert(of@.take(with@.len() as int)[i as int] != with@[i as int]); }
            return false;
        }
        i += 1;
    }
    proof! { assert(of@.take(with@.len() as int) =~= with@); }
    true
}

/// A text without its first characters.
#[verus_spec(r => requires n <= of@.len(), ensures r@ == of@.skip(n as int))]
pub fn skip(of: &str, n: usize) -> String {
    let all = characters(of);
    let rest = part(&all, n, all.len());
    proof! { assert(rest@ =~= of@.skip(n as int)); }
    string(&rest)
}

/// Whether a text has a character outside ASCII.
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < of@.len() && (#[trigger] of@[i]) as u32 > 127)]
pub fn foreign(of: &str) -> bool {
    let all = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k]) as u32 <= 127,
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i] as u32 > 127 {
            proof! { assert(of@[i as int] as u32 > 127); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a text has only special characters.
#[verus_spec(r => ensures r == meaning::wordless(of@))]
pub fn wordless(of: &str) -> bool {
    let all = characters(of);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> meaning::special(#[trigger] of@[k]),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if !special(all[i]) {
            proof! { assert(!meaning::special(of@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// What a string holds.
#[verus_spec(r => ensures r@ == meaning::unescaped(of@))]
pub fn unescaped(of: &str) -> String {
    let all = characters(of);
    let mut out = String::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            meaning::unescaped(of@) =~= out@ + meaning::unescaped(of@.skip(i as int)),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest, from) = (out@, of@.skip(i as int), i as int); }
        let c = all[i];
        if c == '\\' && i + 1 < all.len() && matches!(all[i + 1], '"' | '\'' | '`' | '\\') {
            out.push(all[i + 1]);
            i += 2;
        } else {
            out.push(c);
            i += 1;
        }
        proof! {
            assert(rest.skip(i - from) =~= of@.skip(i as int));
            assert(meaning::unescaped(rest) =~= seq![out@.last()] + meaning::unescaped(rest.skip(i - from)));
            assert(out@ =~= before.push(out@.last()));
        }
    }
    proof! { assert(of@.skip(of@.len() as int) =~= Seq::empty()); }
    out
}

/// Whether a text has two backslashes, one behind the other.
#[verus_spec(r => ensures r == opentide_semantics::text::contains(of@, r"\\"@))]
pub fn doubles(of: &str) -> bool {
    let all = characters(of);
    proof! { reveal_strlit(r"\\"); }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            1 <= i,
            r"\\"@ == seq!['\\', '\\'],
            forall|k: int| 0 < k < i && k < of@.len() ==> !(of@[k - 1] == '\\' && #[trigger] of@[k] == '\\'),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        if all[i - 1] == '\\' && all[i] == '\\' {
            proof! {
                let from = of@.skip(i - 1);
                assert(from.take(2) =~= r"\\"@);
                assert(opentide_semantics::text::starts(from, r"\\"@));
            }
            return true;
        }
        i += 1;
    }
    proof! {
        assert forall|at: int| 0 <= at <= of@.len() implies !opentide_semantics::text::starts(
            #[trigger] of@.skip(at),
            r"\\"@,
        ) by {
            if opentide_semantics::text::starts(of@.skip(at), r"\\"@) {
                let two = of@.skip(at).take(2);
                assert(two[0] == '\\' && two[1] == '\\');
                assert(of@[at] == '\\' && of@[at + 1] == '\\');
            }
        }
    }
    false
}

/// The characters of the string of a `WLD`.
#[verus_spec(r => ensures r@ == meaning::wld_glyphs(of@, escapes), proper(r@))]
pub fn wld_glyphs(of: &str, escapes: bool) -> Vec<Glyph> {
    let all = characters(of);
    let mut out: Vec<Glyph> = Vec::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all@ == of@,
            i <= all@.len(),
            proper(out@),
            meaning::wld_glyphs(of@, escapes) =~= out@ + meaning::wld_glyphs(of@.skip(i as int), escapes),
        decreases all@.len() - i
    ))]
    while i < all.len() {
        proof_decl! { let ghost (before, rest, from) = (out@, of@.skip(i as int), i as int); }
        let c = all[i];
        if c == '\\'
            && i + 1 < all.len()
            && (matches!(all[i + 1], '"' | '\'' | '`' | '\\')
                || (escapes && matches!(all[i + 1], '*' | '?')))
        {
            out.push(Glyph::Plain(all[i + 1]));
            i += 2;
        } else if c == '*' || c == '?' {
            out.push(Glyph::Wild(c));
            i += 1;
        } else {
            out.push(Glyph::Plain(c));
            i += 1;
        }
        proof! {
            assert(rest.skip(i - from) =~= of@.skip(i as int));
            assert(meaning::wld_glyphs(rest, escapes) =~= seq![out@.last()] + meaning::wld_glyphs(rest.skip(i - from), escapes));
            assert(out@ =~= before.push(out@.last()));
        }
    }
    proof! { assert(of@.skip(of@.len() as int) =~= Seq::empty()); }
    out
}

/// A pattern with anything before and behind it.
#[verus_spec(r => ensures r@ == meaning::anywhere(of@), proper(of@) ==> proper(r@))]
pub fn anywhere(of: &[Glyph]) -> Vec<Glyph> {
    let mut out: Vec<Glyph> = Vec::new();
    if of.is_empty() || !matches!(of[0], Glyph::Wild('*')) {
        out.push(Glyph::Wild('*'));
    }
    proof_decl! { let ghost front = out@; }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ =~= front + of@.take(i as int),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        out.push(of[i]);
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    if !matches!(out[out.len() - 1], Glyph::Wild('*')) {
        out.push(Glyph::Wild('*'));
    }
    proof! { assert(out@ =~= meaning::anywhere(of@)); }
    out
}

/// Whether two characters of a value are the same.
#[verus_spec(r => ensures r == (a == b))]
fn same_glyph(a: Glyph, b: Glyph) -> bool {
    match (a, b) {
        (Glyph::Plain(a), Glyph::Plain(b)) | (Glyph::Wild(a), Glyph::Wild(b)) => a == b,
        _ => false,
    }
}

/// Whether two patterns are the same.
#[verus_spec(r => ensures r == (a@ == b@))]
pub fn alike(a: &[Glyph], b: &[Glyph]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a@.len() == b@.len(),
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] a@[k] == b@[k],
        decreases a@.len() - i
    ))]
    while i < a.len() {
        if !same_glyph(a[i], b[i]) {
            return false;
        }
        i += 1;
    }
    proof! { assert(a@ =~= b@); }
    true
}

/// The pattern of a module that they are: `\` keeps a wildcard from being one.
#[verus_spec(r => requires proper(of@), ensures writes(r@, of@))]
pub fn pattern(of: &[Glyph]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ == glob_of(of@.take(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof! { assert(of@.take(i + 1).drop_last() =~= of@.take(i as int)); }
        proof_decl! { let ghost before = out@; }
        match of[i] {
            Glyph::Wild(c) => out.push(c),
            Glyph::Plain(c) => {
                if c == '*' || c == '?' || c == '\\' {
                    out.push('\\');
                }
                out.push(c);
            }
        }
        proof! { assert(out@ =~= before + as_glob(of@[i as int])); }
        i += 1;
    }
    proof! {
        assert(of@.take(of@.len() as int) =~= of@);
        lemma_writes(of@);
    }
    out
}

/// Whether a character of a pattern parts words; `_` and `-` do not where they
/// join.
#[verus_spec(r =>
    ensures
        r == (of matches Glyph::Plain(c) && meaning::special(c) && !(joined && (c == '_' || c
            == '-'))),
)]
fn parts(of: Glyph, joined: bool) -> bool {
    match of {
        Glyph::Plain(c) => special(c) && !(joined && (c == '_' || c == '-')),
        Glyph::Wild(_) => false,
    }
}

/// Whether a pattern has a character that parts words in it.
#[verus_spec(r => ensures r == meaning::parted(of@, if joined { meaning::Cut::Joined } else { meaning::Cut::Split }))]
pub fn parted(of: &[Glyph], joined: bool) -> bool {
    let mut i = 0;
    proof_decl! { let ghost by = if joined { meaning::Cut::Joined } else { meaning::Cut::Split }; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            by == (if joined { meaning::Cut::Joined } else { meaning::Cut::Split }),
            forall|k: int| 0 <= k < i ==> !((#[trigger] of@[k]) matches Glyph::Plain(c) && meaning::special(c)
                && !(by is Joined && (c == '_' || c == '-'))),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        if parts(of[i], joined) {
            proof! { assert(of@[i as int] matches Glyph::Plain(c) && meaning::special(c)); }
            return true;
        }
        i += 1;
    }
    false
}

/// The character it is.
#[verus_spec(r => ensures r == meaning::shown(of))]
fn shown(of: Glyph) -> char {
    match of {
        Glyph::Plain(c) | Glyph::Wild(c) => c,
    }
}

/// The characters of a value.
#[verus_spec(r => ensures r@ == meaning::glyphs(of@), proper(r@))]
fn glyphs_of(of: &[char]) -> Vec<Glyph> {
    let mut out: Vec<Glyph> = Vec::new();
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            proper(out@),
            meaning::glyphs(of@) =~= out@ + meaning::glyphs(of@.skip(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof_decl! { let ghost (before, rest, from) = (out@, of@.skip(i as int), i as int); }
        let c = of[i];
        if c == '\\' && i + 1 < of.len() && of[i + 1].is_ascii_punctuation() {
            out.push(Glyph::Plain(of[i + 1]));
            i += 2;
        } else if c == '*' || c == '?' {
            out.push(Glyph::Wild(c));
            i += 1;
        } else {
            out.push(Glyph::Plain(c));
            i += 1;
        }
        proof! {
            assert(rest.skip(i - from) =~= of@.skip(i as int));
            assert(meaning::glyphs(rest) =~= seq![out@.last()] + meaning::glyphs(rest.skip(i - from)));
            assert(out@ =~= before.push(out@.last()));
        }
    }
    proof! { assert(of@.skip(of@.len() as int) =~= Seq::empty()); }
    out
}

/// The text they are, a wildcard as itself.
#[verus_spec(r => ensures r@ == meaning::literal(of@))]
fn literal(of: &[Glyph]) -> String {
    let mut out = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            out@ =~= meaning::literal(of@.take(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        out.push(shown(of[i]));
        i += 1;
    }
    proof! { assert(of@.take(of@.len() as int) =~= of@); }
    out
}

/// How many backticks have no backslash before them.
#[verus_spec(r => ensures r == meaning::ticks(of@))]
fn ticks(of: &[char]) -> usize {
    let mut n = 0;
    let mut i = 0;
    proof! { assert(of@.skip(0) =~= of@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= i <= of@.len(),
            meaning::ticks(of@) == n + meaning::ticks(of@.skip(i as int)),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        proof_decl! { let ghost (rest, from) = (of@.skip(i as int), i as int); }
        if of[i] == '\\' {
            if of.len() - i < 2 {
                return n;
            }
            i += 2;
        } else {
            if of[i] == '`' {
                n += 1;
            }
            i += 1;
        }
        proof! { assert(rest.skip(i - from) =~= of@.skip(i as int)); }
    }
    proof! { assert(of@.skip(of@.len() as int) =~= Seq::empty()); }
    n
}

/// Whether one of them is a wildcard.
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < of@.len() && (#[trigger] of@[i]) is Wild)]
fn has_wild(of: &[Glyph]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] of@[k]) is Wild),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        if matches!(of[i], Glyph::Wild(_)) {
            proof! { assert(of@[i as int] is Wild); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a text has a space, a tab or the end of a line.
#[verus_spec(r => ensures r == exists|i: int| 0 <= i < of@.len() && meaning::blank(#[trigger] of@[i]))]
fn has_blank(of: &[char]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> !meaning::blank(#[trigger] of@[k]),
        decreases of@.len() - i
    ))]
    while i < of.len() {
        if of[i] == ' ' || ('\u{9}' <= of[i] && of[i] <= '\u{d}') {
            proof! { assert(meaning::blank(of@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

#[verus_verify]
impl Scalar {
    /// A value.
    #[verus_spec(r => ensures r.reads(), r.token@ == token@, proper(r.glyphs@))]
    pub fn read(token: &str) -> Self {
        let all = characters(token);
        let quoted = !all.is_empty() && (all[0] == '"' || all[0] == '\'');
        let inner = if !quoted {
            part(&all, 0, all.len())
        } else if all.len() < 2 {
            Vec::new()
        } else {
            part(&all, 1, all.len() - 1)
        };
        proof! { assert(inner@ =~= meaning::body(token@)); }
        let glyphs = glyphs_of(&inner);
        let text = literal(&glyphs);
        Self {
            token: token.to_owned(),
            quoted,
            body: string(&inner),
            glyphs,
            text,
        }
    }

    /// `null`.
    #[verus_spec(r => requires self.reads(), ensures r == meaning::is_null(self.token@))]
    pub fn null(&self) -> bool {
        !self.quoted && is(&self.token, "null")
    }

    /// `true` or `false`.
    #[verus_spec(r => requires self.reads(), ensures r == meaning::boolean(self.token@))]
    pub fn boolean(&self) -> Option<bool> {
        if is(&self.body, "true") {
            Some(true)
        } else if is(&self.body, "false") {
            Some(false)
        } else {
            None
        }
    }

    /// The keyword between backticks.
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::keyword(self.token@))]
    pub fn keyword(&self) -> Option<String> {
        let all = characters(&self.body);
        let n = all.len();
        if n >= 2 && all[0] == '`' && all[n - 1] == '`' && ticks(&all) == 2 {
            let inner = part(&all, 1, n - 1);
            Some(literal(&glyphs_of(&inner)))
        } else {
            None
        }
    }

    /// Whether they are around a part of it.
    #[verus_spec(r => requires self.reads(), ensures r == meaning::part_keyword(self.token@))]
    pub fn part_keyword(&self) -> bool {
        let all = characters(&self.body);
        self.quoted && ticks(&all) > 0 && self.keyword().is_none()
    }

    /// What is between slashes.
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::slashed(self.token@))]
    pub fn slashed(&self) -> Option<String> {
        let all = characters(&self.body);
        let n = all.len();
        if n > 2 && all[0] == '/' && all[n - 1] == '/' {
            Some(string(&part(&all, 1, n - 1)))
        } else {
            None
        }
    }

    /// The name behind `@`.
    #[verus_spec(r => requires self.reads(), ensures text_in(r) == meaning::parameter(self.token@))]
    pub fn parameter(&self) -> Option<String> {
        let all = characters(&self.token);
        if !all.is_empty() && all[0] == '@' {
            let name = part(&all, 1, all.len());
            proof! { assert(name@ =~= self.token@.skip(1)); }
            Some(string(&name))
        } else {
            None
        }
    }

    /// Whether it has wildcards.
    #[verus_spec(r => requires self.reads(), ensures r == meaning::wild(self.token@))]
    pub fn wild(&self) -> bool {
        if !has_wild(&self.glyphs) {
            return false;
        }
        if !self.quoted {
            return true;
        }
        let all = characters(&self.body);
        !has_blank(&all)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_name_is_compared_in_ascii_lower_case() {
        assert_eq!(lower("User_É_1"), "user_É_1");
        assert!(is("NULL", "null"));
        assert!(!is("nul", "null"));
        assert!(same("a", "a") && !same("a", "A"));
        assert!(starts("c_field", "c_") && starts("c_", "") && !starts("c", "c_"));
        assert_eq!(skip("@né", 1), "né");
        assert_eq!(skip("é", 1), "");
    }

    #[test]
    fn what_a_text_has() {
        assert!(foreign("né") && !foreign("ne"));
        assert!(wordless("-_ .") && wordless("") && !wordless("-a") && !wordless("é"));
        assert!(doubles(r"a\\b") && !doubles(r"a\b\") && !doubles(""));
        assert_eq!(unescaped(r#"\"\'\`\\\d\"#), r#""'`\\d\"#);
    }

    #[test]
    fn a_value_is_its_characters() {
        let of = Scalar::read(r#""a\*b*?\d""#);
        assert!(of.quoted);
        assert_eq!(of.body, r"a\*b*?\d");
        assert_eq!(of.text, r"a*b*?\d");
        assert_eq!(
            of.glyphs,
            [
                Glyph::Plain('a'),
                Glyph::Plain('*'),
                Glyph::Plain('b'),
                Glyph::Wild('*'),
                Glyph::Wild('?'),
                Glyph::Plain('\\'),
                Glyph::Plain('d'),
            ]
        );
        assert_eq!(pattern(&of.glyphs), r"a\*b*?\\d");
        for (token, body) in [("", ""), ("\"", ""), ("''", ""), ("ab", "ab")] {
            assert_eq!(Scalar::read(token).body, body, "{token}");
        }
    }

    #[test]
    fn what_a_value_is() {
        let read = Scalar::read;
        assert!(read("NULL").null() && !read("'null'").null());
        assert_eq!(read("True").boolean(), Some(true));
        assert_eq!(read("'FALSE'").boolean(), Some(false));
        assert_eq!(read("yes").boolean(), None);
        assert_eq!(read("\"`a b`\"").keyword().as_deref(), Some("a b"));
        assert_eq!(read("\"`a` `b`\"").keyword(), None);
        assert!(read("\"x `a`\"").part_keyword() && !read("\"`a`\"").part_keyword());
        assert!(!read(r#""x \`""#).part_keyword());
        assert_eq!(read("\"/a.b/\"").slashed().as_deref(), Some("a.b"));
        assert_eq!(read("//").slashed(), None);
        assert_eq!(read("@user").parameter().as_deref(), Some("user"));
        assert_eq!(read("'@user'").parameter(), None);
        assert!(read("a*").wild() && read("\"a*\"").wild() && read("a? b").wild());
        assert!(!read("\"a* b\"").wild() && !read(r"a\*").wild() && !read("ab").wild());
    }

    #[test]
    fn a_wld_string_is_read_with_or_without_escapes() {
        assert_eq!(
            wld_glyphs(r"\*\\", true),
            [Glyph::Plain('*'), Glyph::Plain('\\')]
        );
        assert_eq!(
            wld_glyphs(r"\*", false),
            [Glyph::Plain('\\'), Glyph::Wild('*')]
        );
        let any = Glyph::Wild('*');
        assert_eq!(anywhere(&[]), [any]);
        assert_eq!(
            anywhere(&[Glyph::Plain('a')]),
            [any, Glyph::Plain('a'), any]
        );
        assert!(alike(&anywhere(&[any]), &[any]));
        assert!(!alike(&[any], &[Glyph::Plain('*')]));
    }

    #[test]
    fn a_joined_value_keeps_its_joiners() {
        let of = |token| Scalar::read(token).glyphs;
        assert!(parted(&of("a-b"), false) && !parted(&of("a-b"), true));
        assert!(parted(&of("a.b"), true) && !parted(&of("a*b?"), false));
        assert!(!parted(&of("é"), false));
    }
}
