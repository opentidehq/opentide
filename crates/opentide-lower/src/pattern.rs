//! Patterns whose one wildcard is `*`: some texts with anything between them.
//!
//! What is proved: the test this writes holds of a value when one of its texts is
//! the pattern's texts with anything between them, whatever characters they have.

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, glob, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Op, Predicate, Term};
use crate::index::test;
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, op_says, says};
#[cfg(verus_keep_ghost)]
use crate::told::{lemma_tests_tell, lemma_text_worth, one_meets, plain, tells, true_when, worth};
use crate::words::{Case, Wildcards};

/// A text in a pattern whose only wildcard is `*`.
#[verus_spec(r =>
    ensures
        r@ == escaped(text@),
)]
pub fn literally(text: &str) -> String {
    let mut out = String::new();
    proof! { assert(text@.skip(0) =~= text@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == text@,
            out@ + escaped(text@.skip(iter.index() as int)) =~= escaped(text@),
    ))]
    for c in text.chars() {
        proof_decl! { let ghost (before, rest) = (out@, text@.skip(iter.index() as int)); }
        if c == '\\' || c == '*' {
            out.push('\\');
        }
        out.push(c);
        proof! {
            assert(rest[0] == c);
            assert(rest.skip(1) =~= text@.skip(iter.index() as int + 1));
            assert(out@ + escaped(rest.skip(1)) =~= before + escaped(rest));
        }
    }
    proof! { assert(out@ + escaped(text@.skip(text@.len() as int)) =~= out@); }
    out
}

/// The pattern of some texts.
#[verus_spec(r =>
    ensures
        r@ == pattern_of(views(texts@)),
)]
fn pattern(texts: &[String]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof_decl! { let ghost all = views(texts@); }
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= texts.len(),
            all == views(texts@),
            out@ + (if i == 0 { pattern_of(all) } else { behind(all.skip(i as int)) }) =~= pattern_of(all),
        decreases texts.len() - i
    ))]
    while i < texts.len() {
        proof_decl! { let ghost (before, rest) = (out@, all.skip(i as int)); }
        if i > 0 {
            out.push('*');
        }
        out.push_str(&literally(&texts[i]));
        proof! {
            assert(rest[0] == texts@[i as int]@);
            assert(rest.skip(1) =~= all.skip(i + 1));
            assert(pattern_of(rest) =~= escaped(rest[0]) + behind(rest.skip(1)));
            assert(out@ + behind(rest.skip(1)) =~= before + (if i == 0 { pattern_of(all) } else { behind(rest) }));
        }
        i += 1;
    }
    out
}

/// Whether a value is like a pattern, given as the texts between its wildcards.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, is_like(v, views(texts@))),
)]
pub fn like(of: &Term, texts: &[String]) -> Predicate {
    let op = Op::Glob(Choice::of(Case::Exact), Wildcards::Star);
    let (own, value) = (of.again(), Term::text(&pattern(texts)));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        let (all, written) = (views(texts@), pattern_of(views(texts@)));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, is_like(v, all)) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, written);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, is_like(v, all)) by {
                Case::Exact.lemma_reads();
                Wildcards::Star.lemma_reads();
                lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(written)]);
                lemma_like(w.env, w.module.tokenizers, v, all);
            }
        }
    }
    r
}

verus! {

/// Some texts, as the definition has them.
pub open spec fn views(of: Seq<String>) -> Seq<Text> {
    of.map_values(|one: String| one@)
}

/// Whether one of a value's texts is some texts with anything between them.
pub open spec fn is_like(v: Value, texts: Seq<Text>) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && (one(#[trigger] listed(one(v))[i]) matches Value::Str(s)
            && glob(s, anything_between(texts)))
}

/// What follows a text in a pattern.
pub open spec fn behind(texts: Seq<Text>) -> Text {
    if texts.len() == 0 {
        Seq::empty()
    } else {
        seq!['*'] + pattern_of(texts)
    }
}

/// The definition's test of a pattern is what this says it is.
proof fn lemma_like(e: Env, own: Map<Text, Text>, v: Value, texts: Seq<Text>)
    ensures
        one_meets(
            e,
            own,
            means::Op::Glob(means::Choice::Set(Wildcards::Star)),
            Case::Exact,
            v,
            seq![Value::Str(pattern_of(texts))],
        ) == is_like(v, texts),
{
    reveal(on_texts);
    let op = means::Op::Glob(means::Choice::Set(Wildcards::Star));
    let (all, asked) = (listed(one(v)), Value::Str(pattern_of(texts)));
    lemma_pattern(texts);
    assert forall|i: int| 0 <= i < all.len() implies (compare(
        e,
        own,
        plain(op, Case::Exact),
        #[trigger] all[i],
        asked,
    ) is True) == (one(all[i]) matches Value::Str(s) && glob(s, anything_between(texts))) by {}
    let values = seq![asked];
    if is_like(v, texts) {
        let i = choose|i: int|
            0 <= i < all.len() && (one(#[trigger] all[i]) matches Value::Str(s) && glob(
                s,
                anything_between(texts),
            ));
        assert(compare(e, own, plain(op, Case::Exact), all[i], values[0]) is True);
    }
}

/// A text in a pattern whose only wildcard is `*`: a `\` before each `\` and `*`.
pub open spec fn escaped(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' || text[0] == '*' {
        seq!['\\', text[0]] + escaped(text.skip(1))
    } else {
        seq![text[0]] + escaped(text.skip(1))
    }
}

/// A pattern of some texts with a `*` between them.
pub open spec fn pattern_of(texts: Seq<Text>) -> Text
    decreases texts.len(),
{
    if texts.len() == 0 {
        Seq::empty()
    } else if texts.len() == 1 {
        escaped(texts[0])
    } else {
        escaped(texts[0]) + seq!['*'] + pattern_of(texts.skip(1))
    }
}

/// The characters of a text, each as itself.
pub open spec fn letters_of(text: Text) -> Seq<Piece>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        seq![Piece::Is(seq![text[0]])] + letters_of(text.skip(1))
    }
}

/// Some texts with anything between them: what a query with wildcards asks for.
pub open spec fn anything_between(texts: Seq<Text>) -> Seq<Piece>
    decreases texts.len(),
{
    if texts.len() == 0 {
        Seq::empty()
    } else if texts.len() == 1 {
        letters_of(texts[0])
    } else {
        letters_of(texts[0]) + seq![Piece::Run] + anything_between(texts.skip(1))
    }
}

/// A text is read as itself, whatever stands behind it.
proof fn lemma_escaped(text: Text, rest: Text)
    ensures
        pieces(escaped(text) + rest, Wildcards::Star, Case::Exact) =~= letters_of(text) + pieces(
            rest,
            Wildcards::Star,
            Case::Exact,
        ),
    decreases text.len(),
{
    if text.len() == 0 {
        assert(escaped(text) + rest =~= rest);
    } else {
        lemma_escaped(text.skip(1), rest);
        let all = escaped(text) + rest;
        let behind = escaped(text.skip(1)) + rest;
        if text[0] == '\\' || text[0] == '*' {
            assert(all.skip(2) =~= behind);
            assert(all[0] == '\\' && all[1] == text[0]);
        } else {
            assert(all.skip(1) =~= behind);
            assert(all[0] == text[0]);
        }
    }
}

/// The definition reads such a pattern as the texts with anything between them.
pub proof fn lemma_pattern(texts: Seq<Text>)
    ensures
        pieces(pattern_of(texts), Wildcards::Star, Case::Exact) =~= anything_between(texts),
    decreases texts.len(),
{
    let none = Seq::<char>::empty();
    assert(pieces(none, Wildcards::Star, Case::Exact) =~= Seq::empty());
    if texts.len() == 1 {
        lemma_escaped(texts[0], none);
        assert(escaped(texts[0]) + none =~= escaped(texts[0]));
    } else if texts.len() > 1 {
        lemma_pattern(texts.skip(1));
        let behind = pattern_of(texts.skip(1));
        let rest = seq!['*'] + behind;
        lemma_escaped(texts[0], rest);
        assert(escaped(texts[0]) + rest =~= pattern_of(texts));
        assert(rest.skip(1) =~= behind);
        assert(pieces(rest, Wildcards::Star, Case::Exact) =~= seq![Piece::Run] + pieces(
            behind,
            Wildcards::Star,
            Case::Exact,
        ));
    }
}

} // verus!
