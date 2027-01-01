//! Patterns whose wildcards are `*` and `?`, in any letter case.
//!
//! What is proved: the test this writes holds of a value when one of its texts is
//! the pattern's, part by part, whatever characters the parts have. A pattern with
//! `*` alone is [`crate::pattern`]'s.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, on_texts};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::{Piece, fold, glob, pieces};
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

/// A part of a pattern.
#[verus_verify]
#[derive(Debug, Clone)]
pub enum Mark {
    /// A text, each character as itself.
    Is(String),
    /// `*`: any run of characters.
    Run,
    /// `?`: any one character.
    One,
}

/// A text in a pattern whose wildcards are `*` and `?`.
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
        if c == '\\' || c == '*' || c == '?' {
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

/// A pattern as a module writes it.
#[verus_spec(r =>
    ensures
        r@ == pattern_of(parts(marks@)),
)]
pub fn written(marks: &[Mark]) -> String {
    let mut out = String::new();
    let mut i = 0;
    proof_decl! { let ghost all = parts(marks@); }
    proof! { assert(all.skip(0) =~= all); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= marks.len(),
            all == parts(marks@),
            out@ + pattern_of(all.skip(i as int)) =~= pattern_of(all),
        decreases marks.len() - i
    ))]
    while i < marks.len() {
        proof_decl! { let ghost (before, rest) = (out@, all.skip(i as int)); }
        match &marks[i] {
            Mark::Is(text) => out.push_str(&literally(text)),
            Mark::Run => out.push('*'),
            Mark::One => out.push('?'),
        }
        proof! {
            assert(rest[0] == part(marks@[i as int]));
            assert(rest.skip(1) =~= all.skip(i + 1));
            assert(out@ + pattern_of(rest.skip(1)) =~= before + pattern_of(rest));
        }
        i += 1;
    }
    out
}

/// Whether a value is like a pattern, in a letter case.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, is_like(v, parts(marks@), case)),
)]
pub fn like(of: &Term, marks: &[Mark], case: Case) -> Predicate {
    let op = Op::Glob(Choice::of(case), Wildcards::StarMark);
    let (own, value) = (of.again(), Term::text(&written(marks)));
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        let all = parts(marks@);
        let text = pattern_of(all);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, is_like(v, parts(marks@), case)) by {
            assert(worth(w, own, at, v));
            lemma_text_worth(w, value, at, text);
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, is_like(v, parts(marks@), case)) by {
                case.lemma_reads();
                Wildcards::StarMark.lemma_reads();
                lemma_tests_tell(w, p, own, op, given, at, v, seq![Value::Str(text)]);
                lemma_like(w.env, w.module.tokenizers, v, all, case);
            }
        }
    }
    r
}

verus! {

/// A part of a pattern, as a language's meaning has it.
pub ghost enum Part {
    /// A text, each character as itself.
    Is(Seq<char>),
    /// `*`: any run of characters.
    Run,
    /// `?`: any one character.
    One,
}

/// The part that a mark is.
pub open spec fn part(of: Mark) -> Part {
    match of {
        Mark::Is(text) => Part::Is(text@),
        Mark::Run => Part::Run,
        Mark::One => Part::One,
    }
}

/// The parts that some marks are.
pub open spec fn parts(of: Seq<Mark>) -> Seq<Part> {
    of.map_values(|one: Mark| part(one))
}

/// Whether one of a value's texts is a pattern's, in a letter case.
pub open spec fn is_like(v: Value, of: Seq<Part>, case: Case) -> bool {
    exists|i: int|
        0 <= i < listed(one(v)).len() && (one(#[trigger] listed(one(v))[i]) matches Value::Str(s)
            && glob(fold(case, s), shape(of, case)))
}

/// A text in a pattern: a `\` before each `\`, `*` and `?`.
pub open spec fn escaped(text: Text) -> Text
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else if text[0] == '\\' || text[0] == '*' || text[0] == '?' {
        seq!['\\', text[0]] + escaped(text.skip(1))
    } else {
        seq![text[0]] + escaped(text.skip(1))
    }
}

/// A pattern as a text.
pub open spec fn pattern_of(of: Seq<Part>) -> Text
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        (match of[0] {
            Part::Is(text) => escaped(text),
            Part::Run => seq!['*'],
            Part::One => seq!['?'],
        }) + pattern_of(of.skip(1))
    }
}

/// The characters of a text, each as itself in a letter case.
pub open spec fn letters(text: Text, case: Case) -> Seq<Piece>
    decreases text.len(),
{
    if text.len() == 0 {
        Seq::empty()
    } else {
        seq![Piece::Is(fold(case, seq![text[0]]))] + letters(text.skip(1), case)
    }
}

/// What a pattern asks for, part by part.
pub open spec fn shape(of: Seq<Part>, case: Case) -> Seq<Piece>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        (match of[0] {
            Part::Is(text) => letters(text, case),
            Part::Run => seq![Piece::Run],
            Part::One => seq![Piece::One],
        }) + shape(of.skip(1), case)
    }
}

/// A text is read as itself, whatever stands behind it.
proof fn lemma_escaped(text: Text, rest: Text, case: Case)
    ensures
        pieces(escaped(text) + rest, Wildcards::StarMark, case) =~= letters(text, case) + pieces(
            rest,
            Wildcards::StarMark,
            case,
        ),
    decreases text.len(),
{
    if text.len() == 0 {
        assert(escaped(text) + rest =~= rest);
    } else {
        lemma_escaped(text.skip(1), rest, case);
        let all = escaped(text) + rest;
        let behind = escaped(text.skip(1)) + rest;
        if text[0] == '\\' || text[0] == '*' || text[0] == '?' {
            assert(all.skip(2) =~= behind);
            assert(all[0] == '\\' && all[1] == text[0]);
        } else {
            assert(all.skip(1) =~= behind);
            assert(all[0] == text[0]);
        }
    }
}

/// The definition reads a pattern as its parts.
pub proof fn lemma_pattern(of: Seq<Part>, case: Case)
    ensures
        pieces(pattern_of(of), Wildcards::StarMark, case) =~= shape(of, case),
    decreases of.len(),
{
    if of.len() > 0 {
        let behind = pattern_of(of.skip(1));
        lemma_pattern(of.skip(1), case);
        match of[0] {
            Part::Is(text) => lemma_escaped(text, behind, case),
            _ => {
                let all = pattern_of(of);
                assert(all.skip(1) =~= behind);
                assert(all[0] == '*' || all[0] == '?');
            },
        }
    }
}

/// The definition's test of a pattern is what this says it is.
proof fn lemma_like(e: Env, own: Map<Text, Text>, v: Value, of: Seq<Part>, case: Case)
    ensures
        one_meets(
            e,
            own,
            means::Op::Glob(means::Choice::Set(Wildcards::StarMark)),
            case,
            v,
            seq![Value::Str(pattern_of(of))],
        ) == is_like(v, of, case),
{
    reveal(on_texts);
    let op = means::Op::Glob(means::Choice::Set(Wildcards::StarMark));
    let (all, asked) = (listed(one(v)), Value::Str(pattern_of(of)));
    lemma_pattern(of, case);
    assert forall|i: int| 0 <= i < all.len() implies (compare(
        e,
        own,
        plain(op, case),
        #[trigger] all[i],
        asked,
    ) is True) == (one(all[i]) matches Value::Str(s) && glob(fold(case, s), shape(of, case))) by {}
    let values = seq![asked];
    if is_like(v, of, case) {
        let i = choose|i: int|
            0 <= i < all.len() && (one(#[trigger] all[i]) matches Value::Str(s) && glob(
                fold(case, s),
                shape(of, case),
            ));
        assert(compare(e, own, plain(op, case), all[i], values[0]) is True);
    }
}

} // verus!
