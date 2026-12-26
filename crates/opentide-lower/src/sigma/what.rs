//! What an entry of a search compares its field with: its values, after the modifiers, each over
//! what the ones before it made.
//!
//! What is proved: a value is refused exactly when `meaning` gives it no reading, and what is made
//! of it is otherwise exactly what `meaning` says that it stands for.
use opentide_sigma::rule::{Scalar, Word};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Several, Sym, What, as_read, bare, base64_offset, becomes, bytes_of, can_be_read,
    encoded, escapable, first, flagged, flags_end, has_flag, has_placeholder, is_flag,
    is_placeholder, is_plain, itself, of_ascii, parts, readable, same_dashes, several, stands_for,
    taken_by, takes, text_in,
};
#[cfg(verus_keep_ghost)]
use super::modifier::modifiers;
use super::modifier::{Modifier, Reading};
use super::value::{Encoding, Pattern, base64, base64_offsets, bytes};
#[cfg(verus_keep_ghost)]
use super::value::{all_syms, encoded_as};
use crate::form::Why;

/// A part that has no lowering: the name of its box, and why.
#[verus_verify]
pub(super) struct Cannot(pub(super) String, pub(super) Why);

/// One that no lowering reads.
#[verus_spec(r =>
    ensures
        r.0@ == name@,
        r.1 is Unsupported,
)]
pub(super) fn unsupported(name: &str) -> Cannot {
    Cannot(name.to_owned(), Why::Unsupported)
}

/// A regular expression.
#[verus_verify]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the flags of a regular expression"
)]
pub(super) struct Regex {
    pub(super) pattern: String,
    pub(super) any_case: bool,
    /// `m`.
    pub(super) lines: bool,
    /// `s`.
    pub(super) dots: bool,
    /// `x`.
    pub(super) spaced: bool,
    /// Whether the rule itself says which part of the field it matches.
    pub(super) anchored: bool,
}

/// A value, as far as the modifiers have made it.
#[verus_verify]
pub(super) enum Made {
    Null,
    Number(Scalar),
    Text(Pattern),
    Encoded(Pattern, Encoding),
    Regex(Regex),
    /// Another field, and whether anything may stand before and after its value.
    Field(String, bool, bool),
    Network(String),
}

verus! {

/// What a regular expression is.
pub(super) open spec fn regex_of(of: Regex) -> meaning::Regex {
    meaning::Regex {
        pattern: of.pattern@,
        any_case: of.any_case,
        lines: of.lines,
        dots: of.dots,
        spaced: of.spaced,
        anchored: of.anchored,
    }
}

/// What a value is.
pub(super) open spec fn what(of: Made) -> What {
    match of {
        Made::Null => What::Null,
        Made::Number(n) => What::Number(n),
        Made::Text(p) => What::Text(p.syms()),
        Made::Encoded(p, how) => What::Encoded(p.syms(), encoded_as(Some(how))),
        Made::Regex(r) => What::Pattern(regex_of(r)),
        Made::Field(name, before, after) => What::Other(name@, before, after),
        Made::Network(n) => What::Network(n@),
    }
}

/// Whether its text is as it should be.
pub(super) open spec fn sound(of: Made) -> bool {
    match of {
        Made::Text(p) | Made::Encoded(p, _) => p.wf(),
        Made::Number(n) => n is Int || n is Real,
        _ => true,
    }
}

/// Whether some values are all of these, and no other.
pub(super) open spec fn are(of: Seq<Made>, all: Several) -> bool {
    &&& forall|i: int| 0 <= i < of.len() ==> sound(#[trigger] of[i])
    &&& forall|w: What| #[trigger] all(w) <==> among(of, w)
}

/// All that a modifier makes of a value.
spec fn made_of(m: Modifier, how: Reading, of: Scalar, from: What) -> Several {
    |w: What| becomes(m, how, of, from, w)
}

/// Whether one of some values is this.
pub(super) open spec fn among(of: Seq<Made>, w: What) -> bool {
    exists|i: int| 0 <= i < of.len() && what(#[trigger] of[i]) == w
}

/// One value is itself.
proof fn lemma_one(of: Seq<Made>)
    requires
        of.len() == 1,
    ensures
        forall|w: What| #[trigger] among(of, w) <==> w == what(of[0]),
{
    assert(among(of, what(of[0])));
}

/// Values behind others.
proof fn lemma_behind(a: Seq<Made>, b: Seq<Made>)
    ensures
        forall|w: What| #[trigger] among(a + b, w) <==> among(a, w) || among(b, w),
{
    assert forall|w: What| #[trigger] among(a + b, w) <==> among(a, w) || among(b, w) by {
        if among(a, w) {
            let i = choose|i: int| 0 <= i < a.len() && what(#[trigger] a[i]) == w;
            assert((a + b)[i] == a[i]);
        }
        if among(b, w) {
            let i = choose|i: int| 0 <= i < b.len() && what(#[trigger] b[i]) == w;
            assert((a + b)[a.len() + i] == b[i]);
        }
        if among(a + b, w) {
            let i = choose|i: int| 0 <= i < (a + b).len() && what(#[trigger] (a + b)[i]) == w;
            if i < a.len() {
                assert(a[i] == (a + b)[i]);
            } else {
                assert(b[i - a.len()] == (a + b)[i]);
            }
        }
    }
}

/// A plain text and the value it is.
proof fn lemma_plain(text: Seq<char>)
    ensures
        text_in(itself(text)) == text,
        is_plain(itself(text)),
{
    assert(text_in(itself(text)) =~= text);
}

/// Flags end at one place.
proof fn lemma_flags_end(of: Seq<char>, n: int, m: int)
    requires
        flags_end(of, n),
        flags_end(of, m),
    ensures
        n == m,
{
    if n < m {
        assert(is_flag(of[n]));
    }
    if m < n {
        assert(is_flag(of[m]));
    }
}

/// The flags at the head of a pattern are of all of it.
proof fn lemma_flagged(of: meaning::Regex, n: int)
    requires
        flags_end(of.pattern, n),
    ensures
        flagged(of) == flagged(
            meaning::Regex {
                pattern: of.pattern.skip(n + 1),
                any_case: of.any_case || has_flag(of.pattern, n, 'i'),
                lines: of.lines || has_flag(of.pattern, n, 'm'),
                dots: of.dots || has_flag(of.pattern, n, 's'),
                spaced: of.spaced || has_flag(of.pattern, n, 'x'),
                ..of
            },
        ),
{
    let m = choose|m: int| flags_end(of.pattern, m);
    lemma_flags_end(of.pattern, m, n);
}

} // verus!

/// Whether a character is a flag of a regular expression.
#[verus_spec(r =>
    ensures
        r == is_flag(c),
)]
fn flag(c: char) -> bool {
    c == 'i' || c == 'm' || c == 's' || c == 'x'
}

/// Where the flags that a pattern has at a place end, if it has any there.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r matches Some(n) ==> from < n < of@.len() && flags_end(of@.skip(from as int), n - from),
        r is None ==> forall|n: int| !#[trigger] flags_end(of@.skip(from as int), n),
)]
fn flags_at(of: &[char], from: usize) -> Option<usize> {
    proof_decl! { let ghost rest = of@.skip(from as int); }
    if of.len() - from < 4 || of[from] != '(' || of[from + 1] != '?' {
        proof! {
            assert forall|n: int| !#[trigger] flags_end(rest, n) by {
                if rest.len() > 1 {
                    assert(rest[0] == of@[from as int] && rest[1] == of@[from + 1]);
                }
            }
        }
        return None;
    }
    let mut n = from + 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from + 2 <= n <= of@.len(),
            rest == of@.skip(from as int),
            forall|i: int| 2 <= i < n - from ==> is_flag(#[trigger] rest[i]),
        ensures
            n < of@.len() ==> !is_flag(of@[n as int]),
        decreases of@.len() - n
    ))]
    while n < of.len() && flag(of[n]) {
        proof! { assert(rest[n - from] == of@[n as int]); }
        n += 1;
    }
    proof! {
        assert(rest[0] == of@[from as int] && rest[1] == of@[from + 1]);
        if n < of@.len() {
            assert(rest[n - from] == of@[n as int]);
        }
    }
    if n < of.len() && of[n] == ')' && n > from + 2 {
        return Some(n);
    }
    proof! {
        assert forall|m: int| !#[trigger] flags_end(rest, m) by {
            if flags_end(rest, m) {
                if m < n - from {
                    assert(is_flag(rest[m]));
                } else if m > n - from {
                    assert(is_flag(rest[n - from]));
                }
            }
        }
    }
    None
}

/// Whether a flag is among the characters between two places.
#[verus_spec(r =>
    requires
        at < end <= of@.len(),
        at + 2 <= end,
    ensures
        r == has_flag(of@.skip(at as int), end - at, c),
)]
fn flag_in(of: &[char], at: usize, end: usize, c: char) -> bool {
    let mut n = at + 2;
    proof_decl! { let ghost rest = of@.skip(at as int); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at + 2 <= n <= end <= of@.len(),
            rest == of@.skip(at as int),
            forall|i: int| 2 <= i < n - at ==> #[trigger] rest[i] != c,
        decreases end - n
    ))]
    while n < end {
        proof! { assert(rest[n - at] == of@[n as int]); }
        if of[n] == c {
            return true;
        }
        n += 1;
    }
    false
}

#[verus_verify]
impl Regex {
    /// A pattern whose leading `(?i)` and the like are flags of their own.
    #[verus_spec(r =>
        ensures
            regex_of(r) == flagged(bare(written@)),
    )]
    fn read(written: &str) -> Self {
        let all = characters(written);
        let mut from = 0;
        let mut of = Self {
            pattern: String::new(),
            any_case: false,
            lines: false,
            dots: false,
            spaced: false,
            anchored: false,
        };
        proof! { assert(all@.skip(0) =~= written@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                from <= all@.len(),
                flagged(bare(written@)) == flagged(meaning::Regex { pattern: all@.skip(from as int), ..regex_of(of) }),
            ensures
                forall|n: int| !#[trigger] flags_end(all@.skip(from as int), n),
            decreases all@.len() - from
        ))]
        while let Some(end) = flags_at(&all, from) {
            proof! {
                let rest = all@.skip(from as int);
                assert(rest.skip(end - from + 1) =~= all@.skip(end + 1));
            }
            proof_decl! { let ghost was = meaning::Regex { pattern: all@.skip(from as int), ..regex_of(of) }; }
            of.any_case = of.any_case || flag_in(&all, from, end, 'i');
            of.lines = of.lines || flag_in(&all, from, end, 'm');
            of.dots = of.dots || flag_in(&all, from, end, 's');
            of.spaced = of.spaced || flag_in(&all, from, end, 'x');
            proof! {
                let now = meaning::Regex { pattern: all@.skip(end + 1), ..regex_of(of) };
                lemma_flagged(was, end - from);
                assert(flagged(was) == flagged(now));
            }
            from = end + 1;
        }
        of.pattern = text_from(&all, from);
        of
    }

    /// The same, which has to match at the start of the field, or up to its end.
    #[verus_spec(r =>
        ensures
            regex_of(r) == meaning::anchored(regex_of(self), start),
    )]
    fn anchored(self, start: bool) -> Self {
        let mut pattern = String::new();
        pattern.push_str(if start { "\\A(?:" } else { "(?:" });
        pattern.push_str(&self.pattern);
        pattern.push_str(if self.spaced { "\n)" } else { ")" });
        if !start {
            pattern.push_str("\\z");
        }
        proof! { assert(pattern@ =~= meaning::anchored(regex_of(self), start).pattern); }
        Self {
            pattern,
            anchored: true,
            ..self
        }
    }
}

/// The characters of a text.
#[verus_spec(r =>
    ensures
        r@ == text@,
)]
pub(super) fn characters(text: &str) -> Vec<char> {
    let mut out = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ =~= text@.take(iter.index() as int),
    ))]
    for c in text.chars() {
        out.push(c);
    }
    proof! { assert(text@.take(text@.len() as int) =~= text@); }
    out
}

/// The text from a place on.
#[verus_spec(r =>
    requires
        from <= of@.len(),
    ensures
        r@ == of@.skip(from as int),
)]
fn text_from(of: &[char], from: usize) -> String {
    let mut out = String::new();
    let mut n = from;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            from <= n <= of@.len(),
            out@ =~= of@.subrange(from as int, n as int),
        decreases of@.len() - n
    ))]
    while n < of.len() {
        out.push(of[n]);
        n += 1;
    }
    proof! { assert(of@.subrange(from as int, n as int) =~= of@.skip(from as int)); }
    out
}

/// The same scalar again.
#[verus_spec(r =>
    ensures
        of is Int || of is Real ==> r == *of,
)]
fn number_again(of: &Scalar) -> Scalar {
    match of {
        Scalar::Int(n) => Scalar::Int(*n),
        Scalar::Real(x) => Scalar::Real(*x),
        _ => Scalar::Unread,
    }
}

/// A value before any modifier.
#[verus_spec(r =>
    ensures
        match r {
            Some(made) => first(*of) == Some(what(made)) && sound(made),
            None => first(*of) is None,
        },
)]
fn begin(of: &Scalar) -> Option<Made> {
    match of {
        Scalar::Null => Some(Made::Null),
        Scalar::Bool(is) => Some(Made::Text(Pattern::plain(if *is {
            "true"
        } else {
            "false"
        }))),
        Scalar::Int(_) | Scalar::Real(_) => Some(Made::Number(number_again(of))),
        Scalar::Text(text) => Some(Made::Text(Pattern::read(text))),
        Scalar::Unread => None,
    }
}

/// The text of a value without wildcards, and how its bytes are made.
#[verus_spec(r =>
    requires
        sound(*of),
    ensures
        match r {
            Some((text, how)) => encoded(what(*of)) == bytes_of(text@, encoded_as(how)) && match what(*of) {
                What::Text(p) | What::Encoded(p, _) => is_plain(p),
                _ => false,
            },
            None => match what(*of) {
                What::Text(p) | What::Encoded(p, _) => !is_plain(p),
                _ => true,
            },
        },
)]
fn plain_text(of: &Made) -> Option<(&str, Option<Encoding>)> {
    let (pattern, how) = match of {
        Made::Text(p) => (p, None),
        Made::Encoded(p, how) => (p, Some(*how)),
        _ => return None,
    };
    let text = pattern.as_plain()?;
    proof! { lemma_plain(text@); }
    Some((text, how))
}

/// A value as `contains`, `startswith` or `endswith` has it.
#[verus_spec(r =>
    requires
        of.wf(),
        m is Contains || m is StartsWith || m is EndsWith,
    ensures
        r.wf(),
        r.syms() == meaning::opened(of.syms(), m),
)]
fn opened(of: Pattern, m: Modifier) -> Pattern {
    match m {
        Modifier::StartsWith => of.open_end(),
        Modifier::EndsWith => of.open_start(),
        _ => of.open_start().open_end(),
    }
}

/// What one modifier makes of one value; `None` where it has nothing to do with it.
#[verus_spec(r =>
    requires
        sound(made),
    ensures
        r is Some == takes(m, how, *of, what(made)),
        r matches Some(all) ==> are(all@, made_of(m, how, *of, what(made))),
)]
fn step(m: Modifier, how: Reading, of: &Scalar, made: Made) -> Option<Vec<Made>> {
    proof_decl! { let ghost from = what(made); }
    let one = match m {
        Modifier::Contains | Modifier::StartsWith | Modifier::EndsWith => open(m, made)?,
        Modifier::AnyCase | Modifier::Lines | Modifier::Dots => {
            let Made::Regex(mut r) = made else {
                return None;
            };
            match m {
                Modifier::AnyCase => r.any_case = true,
                Modifier::Lines => r.lines = true,
                _ => r.dots = true,
            }
            Made::Regex(r)
        }
        Modifier::Re => match of {
            Scalar::Text(pattern) => Made::Regex(Regex::read(pattern)),
            _ => return None,
        },
        Modifier::Wide(high_first) => {
            let Made::Text(p) = made else {
                return None;
            };
            Made::Encoded(
                p,
                if high_first {
                    Encoding::BigEndian
                } else {
                    Encoding::LittleEndian
                },
            )
        }
        Modifier::Marked => {
            let Made::Text(p) = made else {
                return None;
            };
            Made::Encoded(p, Encoding::Marked)
        }
        Modifier::Base64 => {
            let (text, encoding) = plain_text(&made)?;
            Made::Text(Pattern::plain(&base64(&bytes(text, encoding))))
        }
        Modifier::Base64Offset => return offsets(&made),
        Modifier::Cidr => {
            let Made::Text(p) = &made else {
                return None;
            };
            let text = p.as_plain()?;
            proof! { lemma_plain(text@); }
            Made::Network(text.to_owned())
        }
        Modifier::FieldRef => {
            let Made::Text(p) = &made else {
                return None;
            };
            if p.is_empty() {
                return None;
            }
            let text = p.as_plain()?;
            proof! { lemma_plain(text@); }
            Made::Field(text.to_owned(), false, false)
        }
        Modifier::Expand => {
            let has = match &made {
                Made::Text(p) | Made::Encoded(p, _) => p.has_placeholder(),
                Made::Regex(r) => Pattern::plain(&r.pattern).has_placeholder(),
                _ => false,
            };
            if has {
                return None;
            }
            made
        }
        Modifier::Windash => return windash(how, made),
        Modifier::Other => return None,
        _ => made,
    };
    let all = vec![one];
    proof! {
        lemma_one(all@);
        assert(becomes(m, how, *of, from, what(all@[0])));
    }
    Some(all)
}

/// What `contains`, `startswith` or `endswith` makes of a value.
#[verus_spec(r =>
    requires
        sound(made),
        m is Contains || m is StartsWith || m is EndsWith,
    ensures
        forall|how: Reading, of: Scalar| r is Some == #[trigger] takes(m, how, of, what(made)),
        r matches Some(one) ==> sound(one) && forall|how: Reading, of: Scalar, w: What| #[trigger] becomes(m, how, of, what(made), w) <==> w == what(one),
)]
fn open(m: Modifier, made: Made) -> Option<Made> {
    match made {
        Made::Text(p) => Some(Made::Text(opened(p, m))),
        // A text that is UTF-16 stays one: only its ends are open.
        Made::Encoded(p, how) => {
            let high_first = match how {
                Encoding::LittleEndian => false,
                Encoding::BigEndian => true,
                Encoding::Marked => return None,
            };
            let p = p.wide(high_first)?;
            Some(Made::Text(opened(p, m)))
        }
        Made::Field(name, before, after) => Some(Made::Field(
            name,
            before || !matches!(m, Modifier::StartsWith),
            after || !matches!(m, Modifier::EndsWith),
        )),
        Made::Regex(r) => Some(Made::Regex(match m {
            Modifier::StartsWith => r.anchored(true),
            Modifier::EndsWith => r.anchored(false),
            _ => Regex {
                anchored: true,
                ..r
            },
        })),
        _ => None,
    }
}

/// What `base64offset` makes of a value.
#[verus_spec(r =>
    requires
        sound(*made),
    ensures
        forall|how: Reading, of: Scalar| r is Some == #[trigger] takes(Modifier::Base64Offset, how, of, what(*made)),
        r matches Some(all) ==> forall|how: Reading, of: Scalar| are(all@, #[trigger] made_of(Modifier::Base64Offset, how, of, what(*made))),
)]
fn offsets(made: &Made) -> Option<Vec<Made>> {
    let (text, encoding) = plain_text(made)?;
    let of = bytes(text, encoding);
    let texts = base64_offsets(&of);
    let mut all = Vec::with_capacity(3);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= 3,
            all@.len() == n,
            forall|before: int| 0 <= before < 3 ==> (#[trigger] texts@[before])@ == base64_offset(of@, before),
            forall|i: int| 0 <= i < n ==> sound(#[trigger] all@[i]) && what(all@[i]) == What::Text(itself(base64_offset(of@, i))),
        decreases 3 - n
    ))]
    while n < 3 {
        all.push(Made::Text(Pattern::plain(&texts[n])));
        n += 1;
    }
    proof! {
        assert forall|how: Reading, of: Scalar| are(all@, #[trigger] made_of(Modifier::Base64Offset, how, of, what(*made))) by {
            let set = made_of(Modifier::Base64Offset, how, of, what(*made));
            assert forall|w: What| #[trigger] set(w) <==> among(all@, w) by {
                if set(w) {
                    let before = choose|before: int| 0 <= before < 3 && w == What::Text(itself(#[trigger] base64_offset(encoded(what(*made)), before)));
                    assert(what(all@[before]) == w);
                }
                if among(all@, w) {
                    let i = choose|i: int| 0 <= i < all@.len() && what(#[trigger] all@[i]) == w;
                    assert(w == What::Text(itself(base64_offset(encoded(what(*made)), i))));
                }
            }
        }
    }
    Some(all)
}

/// What `windash` makes of a value.
#[verus_spec(r =>
    requires
        sound(made),
    ensures
        forall|of: Scalar| r is Some == #[trigger] takes(Modifier::Windash, how, of, what(made)),
        r matches Some(all) ==> forall|of: Scalar| are(all@, #[trigger] made_of(Modifier::Windash, how, of, what(made))),
)]
fn windash(how: Reading, made: Made) -> Option<Vec<Made>> {
    let Made::Text(p) = made else {
        return None;
    };
    let texts = match how {
        Reading::Flags => p.windash(false)?,
        Reading::Every => p.windash(true)?,
        Reading::Alike => vec![p.one_dash()],
    };
    proof_decl! { let ghost from = what(Made::Text(p)); }
    let mut all = Vec::with_capacity(texts.len());
    proof_decl! { let ghost given = texts@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            forall|i: int| 0 <= i < given.len() ==> (#[trigger] given[i]).wf(),
            all@.len() == iter.index(),
            forall|i: int| 0 <= i < iter.index() ==> #[trigger] all@[i] == Made::Text(given[i]),
    ))]
    for text in texts {
        all.push(Made::Text(text));
    }
    proof! {
        assert forall|of: Scalar| are(all@, #[trigger] made_of(Modifier::Windash, how, of, from)) by {
            let set = made_of(Modifier::Windash, how, of, from);
            assert forall|w: What| #[trigger] set(w) <==> among(all@, w) by {
                if set(w) {
                    let q = w->Text_0;
                    if how is Alike {
                        assert(what(all@[0]) == w);
                    } else {
                        assert(all_syms(given).contains(q));
                        let i = choose|i: int| 0 <= i < all_syms(given).len() && all_syms(given)[i] == q;
                        assert(what(all@[i]) == w);
                    }
                }
                if among(all@, w) {
                    let i = choose|i: int| 0 <= i < all@.len() && what(#[trigger] all@[i]) == w;
                    assert(all@[i] == Made::Text(given[i]));
                    if !(how is Alike) {
                        assert(all_syms(given)[i] == given[i].syms());
                        assert(all_syms(given).contains(given[i].syms()));
                    }
                }
            }
        }
    }
    Some(all)
}

/// Where a modifier that makes several values out of one is there a second time.
#[verus_spec(r =>
    ensures
        match r {
            Some(n) => n < ms@.len() && !meaning::once(ms@),
            None => meaning::once(ms@),
        },
)]
pub(super) fn again(ms: &[Modifier]) -> Option<usize> {
    let (mut dashes, mut offsets) = (false, false);
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= ms@.len(),
            meaning::once(ms@.take(n as int)),
            dashes == exists|i: int| 0 <= i < n && (#[trigger] ms@[i]) is Windash,
            offsets == exists|i: int| 0 <= i < n && (#[trigger] ms@[i]) is Base64Offset,
        decreases ms@.len() - n
    ))]
    while n < ms.len() {
        let second = match ms[n] {
            Modifier::Windash => {
                let was = dashes;
                dashes = true;
                was
            }
            Modifier::Base64Offset => {
                let was = offsets;
                offsets = true;
                was
            }
            _ => false,
        };
        if second {
            proof! { lemma_twice(ms@, n as int); }
            return Some(n);
        }
        proof! { lemma_once_more(ms@, n as int); }
        n += 1;
    }
    proof! { assert(ms@.take(n as int) =~= ms@); }
    None
}

verus! {

/// A second one of a modifier that is read once.
proof fn lemma_twice(ms: Seq<Modifier>, n: int)
    requires
        0 <= n < ms.len(),
        several(ms[n]),
        exists|i: int| 0 <= i < n && #[trigger] ms[i] == ms[n],
    ensures
        !meaning::once(ms),
{
    let i = choose|i: int| 0 <= i < n && #[trigger] ms[i] == ms[n];
    assert(several(ms[i]));
}

/// One more modifier that is not such a second one.
proof fn lemma_once_more(ms: Seq<Modifier>, n: int)
    requires
        0 <= n < ms.len(),
        meaning::once(ms.take(n)),
        several(ms[n]) ==> forall|i: int| 0 <= i < n ==> #[trigger] ms[i] != ms[n],
    ensures
        meaning::once(ms.take(n + 1)),
{
    let (less, more) = (ms.take(n), ms.take(n + 1));
    assert forall|i: int, j: int|
        0 <= i < j < more.len() && several(#[trigger] more[i]) implies #[trigger] more[j]
        != more[i] by {
        if j < n {
            assert(less[i] == more[i] && less[j] == more[j]);
        } else {
            assert(ms[i] == more[i]);
        }
    }
}

} // verus!

/// What one value of an entry stands for, and whether the two readings of `windash` part for it.
/// `names` are those of the modifiers, for the box of one that has nothing to do with the value.
#[verus_spec(r =>
    requires
        ms@ == modifiers(names@),
    ensures
        match r {
            Ok((all, parted)) => {
                &&& readable(*of, ms@, how)
                &&& are(all@, stands_for(*of, ms@, how))
                &&& how is Flags ==> parted == parts(*of, ms@)
            },
            Err(_) => !readable(*of, ms@, how),
        },
)]
pub(super) fn read(
    of: &Scalar,
    names: &[Word],
    ms: &[Modifier],
    how: Reading,
) -> Result<(Vec<Made>, bool), Cannot> {
    // Before anything is expanded: a modifier that makes several values of one is read once.
    if let Some(n) = again(ms) {
        return Err(match names.get(n) {
            Some(name) => unsupported(&name.text),
            None => unsupported("value"),
        });
    }
    let Some(start) = begin(of) else {
        proof! { lemma_not_taken(*of, ms@, how, 0); }
        return Err(unsupported("value"));
    };
    let mut now = vec![start];
    let mut parted = false;
    let mut n = 0;
    proof! {
        lemma_one(now@);
        assert(ms@.take(0) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= ms@.len(),
            ms@.len() == names@.len(),
            taken_by(*of, ms@.take(n as int), how),
            are(now@, meaning::made(*of, ms@.take(n as int), how)),
            how is Flags ==> parted == parts(*of, ms@.take(n as int)),
        decreases ms@.len() - n
    ))]
    while n < ms.len() {
        proof_decl! { let ghost (done, from) = (ms@.take(n as int), now@); }
        proof! { assert(ms@.take(n + 1) =~= done.push(ms@[n as int])); }
        if matches!(ms[n], Modifier::Windash) && !parted {
            parted = some_part(&now);
        }
        proof! { lemma_parts(*of, done, ms@[n as int], how, from); }
        match next(ms[n], how, of, now) {
            Some(all) => {
                proof! { lemma_step(*of, done, ms@[n as int], how, from, all@); }
                now = all;
            }
            None => {
                proof! {
                    lemma_refused(*of, done, ms@[n as int], how, from);
                    lemma_not_taken(*of, ms@, how, n + 1);
                }
                let name: &str = &names[n].text;
                return Err(match ms[n] {
                    Modifier::Expand => Cannot(name.to_owned(), Why::Unresolved),
                    _ => unsupported(name),
                });
            }
        }
        n += 1;
    }
    proof! { assert(ms@.take(n as int) =~= ms@); }
    proof_decl! { let ghost from = now@; }
    match ended(now) {
        Some(all) => {
            proof! { lemma_ended(*of, ms@, how, from, all@); }
            Ok((all, parted))
        }
        None => {
            proof! { lemma_unread(*of, ms@, how, from); }
            Err(unsupported("utf16"))
        }
    }
}

verus! {

/// Whether all of these are taken, and what each is made into is among those.
spec fn stepped(m: Modifier, how: Reading, of: Scalar, from: Seq<Made>, to: Seq<Made>) -> bool {
    &&& forall|i: int| 0 <= i < from.len() ==> takes(m, how, of, what(#[trigger] from[i]))
    &&& forall|i: int| 0 <= i < to.len() ==> sound(#[trigger] to[i])
    &&& forall|w: What| #[trigger] among(to, w) <==> comes_of(m, how, of, from, w)
}

/// Whether something is made of one of these.
spec fn comes_of(m: Modifier, how: Reading, of: Scalar, from: Seq<Made>, w: What) -> bool {
    exists|i: int| 0 <= i < from.len() && becomes(m, how, of, what(#[trigger] from[i]), w)
}

/// One more modifier, which takes all that the ones before it made.
proof fn lemma_step(
    of: Scalar,
    done: Seq<Modifier>,
    m: Modifier,
    how: Reading,
    from: Seq<Made>,
    to: Seq<Made>,
)
    requires
        taken_by(of, done, how),
        are(from, meaning::made(of, done, how)),
        stepped(m, how, of, from, to),
    ensures
        taken_by(of, done.push(m), how),
        are(to, meaning::made(of, done.push(m), how)),
{
    let before = meaning::made(of, done, how);
    let after = meaning::made(of, done.push(m), how);
    assert(done.push(m).drop_last() =~= done);
    assert forall|u: What| #[trigger] before(u) implies takes(m, how, of, u) by {
        assert(among(from, u));
    }
    assert forall|w: What| #[trigger] after(w) <==> among(to, w) by {
        assert(among(to, w) <==> comes_of(m, how, of, from, w));
        assert(after(w) <==> exists|u: What| #[trigger] before(u) && becomes(m, how, of, u, w));
        if after(w) {
            let u = choose|u: What| #[trigger] before(u) && becomes(m, how, of, u, w);
            assert(among(from, u));
        }
        if comes_of(m, how, of, from, w) {
            let i = choose|i: int|
                0 <= i < from.len() && becomes(m, how, of, what(#[trigger] from[i]), w);
            assert(among(from, what(from[i])));
            assert(before(what(from[i])));
        }
    }
}

/// One more modifier, which has nothing to do with something that the ones before it made.
proof fn lemma_refused(of: Scalar, done: Seq<Modifier>, m: Modifier, how: Reading, from: Seq<Made>)
    requires
        are(from, meaning::made(of, done, how)),
        exists|i: int| 0 <= i < from.len() && !takes(m, how, of, what(#[trigger] from[i])),
    ensures
        !taken_by(of, done.push(m), how),
{
    let before = meaning::made(of, done, how);
    assert(done.push(m).drop_last() =~= done);
    let i = choose|i: int| 0 <= i < from.len() && !takes(m, how, of, what(#[trigger] from[i]));
    assert(among(from, what(from[i])));
    assert(before(what(from[i])));
}

/// Whether some value has a dash that pySigma leaves alone.
spec fn parting(of: Seq<Made>) -> bool {
    exists|i: int|
        0 <= i < of.len() && ((#[trigger] of[i]) matches Made::Text(p) && !same_dashes(p.syms()))
}

/// Whether the readings of `windash` part, one modifier on.
proof fn lemma_parts(of: Scalar, done: Seq<Modifier>, m: Modifier, how: Reading, from: Seq<Made>)
    requires
        are(from, meaning::made(of, done, how)),
    ensures
        how is Flags ==> parts(of, done.push(m)) == (parts(of, done) || m is Windash && parting(
            from,
        )),
{
    let before = meaning::made(of, done, how);
    assert(done.push(m).drop_last() =~= done);
    if how is Flags && m is Windash {
        if parting(from) {
            let i = choose|i: int|
                0 <= i < from.len() && ((#[trigger] from[i]) matches Made::Text(p) && !same_dashes(
                    p.syms(),
                ));
            assert(among(from, what(from[i])));
            assert(before(what(from[i])));
        }
        if exists|u: What| #[trigger] before(u) && (u matches What::Text(p) && !same_dashes(p)) {
            let u = choose|u: What| #[trigger]
                before(u) && (u matches What::Text(p) && !same_dashes(p));
            assert(among(from, u));
        }
    }
}

/// The values when no modifier is left.
proof fn lemma_ended(of: Scalar, ms: Seq<Modifier>, how: Reading, from: Seq<Made>, to: Seq<Made>)
    requires
        meaning::once(ms),
        taken_by(of, ms, how),
        are(from, meaning::made(of, ms, how)),
        from.len() == to.len(),
        forall|i: int| 0 <= i < from.len() ==> can_be_read(what(#[trigger] from[i])),
        forall|i: int|
            0 <= i < to.len() ==> sound(#[trigger] to[i]) && what(to[i]) == as_read(what(from[i])),
    ensures
        readable(of, ms, how),
        are(to, stands_for(of, ms, how)),
{
    let before = meaning::made(of, ms, how);
    let after = stands_for(of, ms, how);
    assert forall|u: What| #[trigger] before(u) implies can_be_read(u) by {
        assert(among(from, u));
    }
    assert forall|w: What| #[trigger] after(w) <==> among(to, w) by {
        if after(w) {
            let u = choose|u: What| #[trigger] before(u) && as_read(u) == w;
            assert(among(from, u));
            let i = choose|i: int| 0 <= i < from.len() && what(#[trigger] from[i]) == u;
            assert(what(to[i]) == w);
        }
        if among(to, w) {
            let i = choose|i: int| 0 <= i < to.len() && what(#[trigger] to[i]) == w;
            assert(among(from, what(from[i])));
            assert(before(what(from[i])));
        }
    }
}

/// One of them has no reading.
proof fn lemma_unread(of: Scalar, ms: Seq<Modifier>, how: Reading, from: Seq<Made>)
    requires
        are(from, meaning::made(of, ms, how)),
        exists|i: int| 0 <= i < from.len() && !can_be_read(what(#[trigger] from[i])),
    ensures
        !readable(of, ms, how),
{
    let before = meaning::made(of, ms, how);
    let i = choose|i: int| 0 <= i < from.len() && !can_be_read(what(#[trigger] from[i]));
    assert(among(from, what(from[i])));
    assert(before(what(from[i])));
}

/// A value that is not taken by the first `n` modifiers is not by all.
proof fn lemma_not_taken(of: Scalar, ms: Seq<Modifier>, how: Reading, n: int)
    requires
        0 <= n <= ms.len(),
        !taken_by(of, ms.take(n), how),
    ensures
        !taken_by(of, ms, how),
    decreases ms.len() - n,
{
    if n == ms.len() {
        assert(ms.take(n) =~= ms);
    } else {
        assert(ms.take(n + 1).drop_last() =~= ms.take(n));
        lemma_not_taken(of, ms, how, n + 1);
    }
}

} // verus!

/// What a modifier makes of some values.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < from@.len() ==> sound(#[trigger] from@[i]),
    ensures
        match r {
            Some(to) => stepped(m, how, *of, from@, to@),
            None => exists|i: int| 0 <= i < from@.len() && !takes(m, how, *of, what(#[trigger] from@[i])),
        },
)]
fn next(m: Modifier, how: Reading, of: &Scalar, from: Vec<Made>) -> Option<Vec<Made>> {
    let mut out: Vec<Made> = Vec::with_capacity(from.len());
    proof_decl! { let ghost given = from@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            forall|i: int| 0 <= i < given.len() ==> sound(#[trigger] given[i]),
            stepped(m, how, *of, given.take(iter.index() as int), out@),
    ))]
    for made in from {
        proof_decl! { let ghost (k, before) = (iter.index() as int, out@); }
        proof! { assert(given[k] == made); }
        let mut all = step(m, how, of, made)?;
        proof_decl! { let ghost more = all@; }
        out.append(&mut all);
        proof! {
            assert(out@ =~= before + more);
            lemma_behind(before, more);
            let (less, now) = (given.take(k), given.take(k + 1));
            let set = made_of(m, how, *of, what(made));
            assert forall|i: int| 0 <= i < now.len() implies takes(m, how, *of, what(#[trigger] now[i])) by {
                if i < k {
                    assert(less[i] == now[i]);
                }
            }
            assert forall|i: int| 0 <= i < out@.len() implies sound(#[trigger] out@[i]) by {
                if i < before.len() {
                    assert(before[i] == out@[i]);
                } else {
                    assert(more[i - before.len()] == out@[i]);
                }
            }
            assert forall|w: What| #[trigger] among(out@, w) <==> comes_of(m, how, *of, now, w) by {
                assert(set(w) <==> among(more, w));
                assert(among(before, w) <==> comes_of(m, how, *of, less, w));
                if comes_of(m, how, *of, less, w) {
                    let i = choose|i: int| 0 <= i < less.len() && becomes(m, how, *of, what(#[trigger] less[i]), w);
                    assert(now[i] == less[i]);
                }
                if set(w) {
                    assert(now[k] == made);
                }
                if comes_of(m, how, *of, now, w) {
                    let i = choose|i: int| 0 <= i < now.len() && becomes(m, how, *of, what(#[trigger] now[i]), w);
                    if i < k {
                        assert(less[i] == now[i]);
                    }
                }
            }
        }
    }
    proof! { assert(given.take(given.len() as int) =~= given); }
    Some(out)
}

/// Whether some value has a dash that pySigma leaves alone.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> sound(#[trigger] of@[i]),
    ensures
        r == parting(of@),
)]
fn some_part(of: &[Made]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            forall|i: int| 0 <= i < n ==> !((#[trigger] of@[i]) matches Made::Text(p) && !same_dashes(p.syms())),
        decreases of@.len() - n
    ))]
    while n < of.len() {
        if let Made::Text(p) = &of[n] {
            let same = p.same_dashes();
            if !same {
                return true;
            }
        }
        n += 1;
    }
    false
}

/// The values when no modifier is left: a text that is still to be encoded has its bytes read as
/// characters.
#[verus_spec(r =>
    requires
        forall|i: int| 0 <= i < of@.len() ==> sound(#[trigger] of@[i]),
    ensures
        match r {
            Some(all) => {
                &&& forall|i: int| 0 <= i < of@.len() ==> can_be_read(what(#[trigger] of@[i]))
                &&& all@.len() == of@.len()
                &&& forall|i: int| 0 <= i < all@.len() ==> sound(#[trigger] all@[i]) && what(all@[i]) == as_read(what(of@[i]))
            },
            None => exists|i: int| 0 <= i < of@.len() && !can_be_read(what(#[trigger] of@[i])),
        },
)]
fn ended(of: Vec<Made>) -> Option<Vec<Made>> {
    let mut out = Vec::with_capacity(of.len());
    proof_decl! { let ghost given = of@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            forall|i: int| 0 <= i < given.len() ==> sound(#[trigger] given[i]),
            out@.len() == iter.index(),
            forall|i: int| 0 <= i < iter.index() ==> can_be_read(what(#[trigger] given[i])),
            forall|i: int| 0 <= i < out@.len() ==> sound(#[trigger] out@[i]) && what(out@[i]) == as_read(what(given[i])),
    ))]
    for made in of {
        proof! { assert(given[iter.index() as int] == made); }
        let made = match made {
            Made::Encoded(p, Encoding::LittleEndian) => Made::Text(p.wide(false)?),
            Made::Encoded(p, Encoding::BigEndian) => Made::Text(p.wide(true)?),
            Made::Encoded(_, Encoding::Marked) => return None,
            other => other,
        };
        out.push(made);
    }
    Some(out)
}
