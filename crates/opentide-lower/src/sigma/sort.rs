//! What a field is compared with, by kind: one test for all that one operator compares.
//!
//! What is proved: the test of a kind comes to what `meaning` says of the things of that kind.
use opentide_mir::{Value as Known, as_text as shown};
use opentide_sigma::Dialect as Taxonomy;
use opentide_sigma::rule::Scalar;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::as_one;
#[cfg(verus_keep_ghost)]
use super::like::{lemma_shape, shape_holds};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Says, Several, Sort, What, answer, any_case, any_case_of_one, as_syms, case_of,
    compared, flags_of, has_case, is_like, itself, like, matching, number_of, of_sort, sort_of, tested,
    within,
};
#[cfg(verus_keep_ghost)]
use super::test::{constant_is, lemma_tested, listed_as, one_of, put_so, stands};
use super::test::ask;
use super::unknown;
#[cfg(verus_keep_ghost)]
use super::value::{lemma_shown, shaped, shown_as};
use super::value::{Pattern, Shape};
use super::what::Made;
#[cfg(verus_keep_ghost)]
use super::what::{among, are, sound, what};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, lemma_several, op_says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_is;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, comes_to, may_be, only};
use crate::words::{As, Case, Dialect, Span, Wildcards};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, conversion, converted, folded, on_texts, said};
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, one};

/// How a regular expression is read beside its pattern.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) struct Flags {
    pub(super) any_case: bool,
    pub(super) lines: bool,
    pub(super) dots: bool,
    pub(super) spaced: bool,
    pub(super) anchored: bool,
}

/// A kind of thing that a field is compared with.
#[verus_verify]
#[derive(Clone, Copy)]
pub(super) enum Kind {
    Null,
    Empty,
    /// Texts and numbers.
    Texts,
    Patterns(Flags),
    Others(bool, bool),
    Networks,
}

verus! {

/// What a kind is.
pub(super) open spec fn sort(of: Kind) -> Sort {
    match of {
        Kind::Null => Sort::Null,
        Kind::Empty => Sort::Empty,
        Kind::Texts => Sort::Texts,
        Kind::Patterns(f) => Sort::Patterns(read_with(f, Seq::empty())),
        Kind::Others(before, after) => Sort::Others(before, after),
        Kind::Networks => Sort::Networks,
    }
}

/// A pattern read with some flags.
pub(super) open spec fn read_with(f: Flags, pattern: Text) -> meaning::Regex {
    meaning::Regex {
        pattern,
        any_case: f.any_case,
        lines: f.lines,
        dots: f.dots,
        spaced: f.spaced,
        anchored: f.anchored,
    }
}

/// Those of some values that are of a kind.
pub(super) open spec fn picked(all: Seq<Made>, sort: Sort) -> Seq<What>
    decreases all.len(),
{
    if all.len() == 0 {
        Seq::empty()
    } else if sort_of(what(all.last())) == sort {
        picked(all.drop_last(), sort).push(what(all.last()))
    } else {
        picked(all.drop_last(), sort)
    }
}

/// They are those, and no other.
pub(super) proof fn lemma_picked(all: Seq<Made>, sort: Sort)
    ensures
        forall|i: int| 0 <= i < picked(all, sort).len() ==> sort_of(#[trigger] picked(all, sort)[i]) == sort && among(all, picked(all, sort)[i]),
        forall|w: What| #[trigger] among(all, w) && sort_of(w) == sort ==> exists|i: int| 0 <= i < picked(all, sort).len() && w == #[trigger] picked(all, sort)[i],
    decreases all.len(),
{
    if all.len() > 0 {
        let (less, last) = (all.drop_last(), all.last());
        let (before, after) = (picked(less, sort), picked(all, sort));
        lemma_picked(less, sort);
        assert forall|i: int| 0 <= i < after.len() implies sort_of(#[trigger] after[i]) == sort && among(all, after[i]) by {
            if i < before.len() {
                assert(before[i] == after[i]);
                let k = choose|k: int| 0 <= k < less.len() && what(#[trigger] less[k]) == before[i];
                assert(all[k] == less[k]);
            } else {
                assert(all[all.len() - 1] == last);
            }
        }
        assert forall|w: What| #[trigger] among(all, w) && sort_of(w) == sort implies exists|i: int| 0 <= i < after.len() && w == #[trigger] after[i] by {
            let k = choose|k: int| 0 <= k < all.len() && what(#[trigger] all[k]) == w;
            if k < less.len() {
                assert(less[k] == all[k]);
                assert(among(less, w));
                let i = choose|i: int| 0 <= i < before.len() && w == #[trigger] before[i];
                assert(after[i] == w);
            } else {
                assert(after[after.len() - 1] == w);
            }
        }
    }
}

/// So they are the things of that kind in a set that the values are.
proof fn lemma_set(all: Seq<Made>, set: Several, sort: Sort)
    requires
        are(all, set),
    ensures
        listed_as(picked(all, sort), of_sort(set, sort)),
{
    lemma_picked(all, sort);
    let (of, group) = (picked(all, sort), of_sort(set, sort));
    assert forall|w: What| #[trigger] group(w) implies exists|i: int| 0 <= i < of.len() && w == #[trigger] of[i] by {
        assert(set(w));
        assert(among(all, w));
    }
    assert forall|i: int| 0 <= i < of.len() implies group(#[trigger] of[i]) by {
        assert(among(all, of[i]));
        assert(set(of[i]));
    }
}

/// Whether a predicate of a field comes to what the meaning says of the things of a kind.
pub(super) open spec fn says_kind(r: Predicate, subject: Term, all: Seq<Made>, sort: Sort, exact: bool, dialect: Dialect) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all, set) ==> may_be(
            w,
            r,
            at,
            only(#[trigger] compared(q, v, set, sort, exact)),
        )
}

/// How a text or a number is compared.
spec fn shape_of(of: Made) -> Shape {
    match of {
        Made::Text(p) => p.shape_is(),
        _ => Shape::Whole,
    }
}

/// Whether a constant of a test stands for a text or a number under the operator of a shape.
spec fn written_as(v: Value, of: What, shape: Shape) -> bool {
    &&& !(v is List)
    &&& as_text(v) matches Some(t) && if shape is Glob {
        t == shown_as(as_syms(of))
    } else {
        as_syms(of) == shaped(shape, t)
    }
}

/// Whether an operator is that of a shape.
spec fn is_shape(op: Op, shape: Shape) -> bool {
    match shape {
        Shape::Whole => op is Eq,
        Shape::Prefix => op is Prefix,
        Shape::Suffix => op is Suffix,
        Shape::Contains => op is Contains,
        Shape::Glob => op matches Op::Glob(_, w) && w is StarMark,
    }
}

/// Whether the letter case of an operator is taken as this.
spec fn cased_as(q: Asked, op: Op, case: Case) -> bool {
    forall|c: means::Choice<Case>| #[trigger] case_says(op, c) ==> taken(q.env, c) == case
}

/// A test of texts compares one value with a constant as two texts, where the value has one.
proof fn lemma_texts(q: Asked, own: Map<Text, Text>, t: means::Test, a: Value, v: Value, b: Text)
    requires
        t.convert == Some(means::Choice::Set(As::Str)),
        t.op is Eq || t.op is Prefix || t.op is Suffix || t.op is Contains || t.op is Glob || t.op is Regex,
        !(v is List),
        as_text(v) == Some(b),
    ensures
        compare(q.env, own, t, a, v) == match as_text(a) {
            Some(text) if !meaning::is_nothing(a) => if t.op is Eq {
                said(fold(taken(q.env, t.case), text) == fold(taken(q.env, t.case), b))
            } else {
                on_texts(q.env, own, t.op, taken(q.env, t.case), text, b)
            },
            _ => Truth::Unknown,
        },
{
    super::column::lemma_one_is_one(a);
    let case = taken(q.env, t.case);
    if let Some(text) = as_text(a) {
        assert(as_text(one(a)) == Some(text));
        assert(converted(Some(As::Str), one(a), one(v)) == Some((Value::Str(text), Value::Str(b))));
        assert(conversion(t.op, Some(As::Str)) == Some(As::Str));
        assert(key(folded(case, Value::Str(text))) == Key::Str(fold(case, text)));
        assert(key(folded(case, Value::Str(b))) == Key::Str(fold(case, b)));
    } else {
        assert(as_text(one(a)) is None);
    }
}

/// The operator of a shape says of two texts what the pattern does.
proof fn lemma_shape_says(q: Asked, own: Map<Text, Text>, op: Op, o: means::Op, of: What, shape: Shape, case: Case, text: Text, b: Text)
    requires
        is_shape(op, shape),
        op_says(op, o),
        if shape is Glob {
            b == shown_as(as_syms(of))
        } else {
            as_syms(of) == shaped(shape, b)
        },
    ensures
        said(is_like(text, as_syms(of), case)) == if o is Eq {
            said(fold(case, text) == fold(case, b))
        } else {
            on_texts(q.env, own, o, case, text, b)
        },
{
    reveal(on_texts);
    if shape is Glob {
        Wildcards::StarMark.lemma_reads();
        lemma_shown(as_syms(of), case);
    } else {
        lemma_shape(shape, text, b, case);
    }
}

/// The operator of a shape says of a constant what the meaning does of the thing.
proof fn lemma_like(q: Asked, own: Map<Text, Text>, op: Op, v: Value, of: What, shape: Shape, case: Case)
    requires
        is_shape(op, shape),
        cased_as(q, op, case),
        written_as(v, of, shape),
    ensures
        stands(q, own, op, Some(As::Str), v, of, like(case)),
{
    hide(compare);
    hide(is_like);
    let b = as_text(v)->0;
    assert(as_text(v) == Some(b));
    assert forall|t: means::Test, a: Value| put_so(t, Some(As::Str), false) && op_says(op, t.op) && case_says(op, t.case) implies #[trigger] compare(q.env, own, t, a, v) == like(case)(a, of) by {
        lemma_texts(q, own, t, a, v, b);
        if let Some(text) = as_text(a) {
            lemma_shape_says(q, own, op, t.op, of, shape, case, text, b);
        }
    }
}

} // verus!

/// The letter case of a test: `Simple` in place of `Full` where a language compares character with
/// character, as a regular expression does.
#[verus_spec(r =>
    ensures
        forall|q: Asked, c: means::Choice<Case>| #[trigger] form::option::<Case>(r.formal()) == Some(c) ==> #[trigger] taken(q.env, c) == if !ignored {
            Case::Exact
        } else if by_character {
            any_case_of_one(q)
        } else {
            any_case(q)
        },
)]
pub(super) fn letter_case(ignored: bool, by_character: bool) -> Choice<Case> {
    if !ignored {
        proof! { Case::Exact.lemma_reads(); }
        return Choice::of(Case::Exact);
    }
    let why = unknown("letter_case");
    let of = vec![
        Case::Ascii,
        Case::Simple,
        if by_character {
            Case::Simple
        } else {
            Case::Full
        },
    ];
    proof_decl! { let ghost all = of@; }
    let r = Choice::one_of(&why, of);
    proof! {
        assert forall|q: Asked, c: means::Choice<Case>| #[trigger] form::option::<Case>(r.formal()) == Some(c) implies #[trigger] taken(q.env, c) == if by_character {
            any_case_of_one(q)
        } else {
            any_case(q)
        } by {
            lemma_several(why, all, c);
        }
    }
    r
}

/// A number as a constant.
#[verus_spec(r =>
    requires
        *of is Int || *of is Real,
    ensures
        constant_is(r, number_of(*of)),
)]
fn number(of: &Scalar) -> Term {
    let n = match of {
        Scalar::Int(n) => Constant::Int(*n),
        Scalar::Real(x) => Constant::Real(*x),
        _ => Constant::Missing,
    };
    proof_decl! { let ghost n_is = n; }
    let r = Term::constant(n);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies x == means::Term::Const(number_of(*of)) by {
            lemma_constant_is(n_is, x->Const_0);
        }
    }
    r
}

/// A number as a text.
#[verus_spec(r =>
    requires
        *of is Int || *of is Real,
    ensures
        as_text(number_of(*of)) == Some(r@),
)]
pub(super) fn as_shown(of: &Scalar) -> String {
    let of = match of {
        Scalar::Int(n) => Known::Int(*n),
        Scalar::Real(x) => Known::Real(x.to_bits()),
        _ => Known::Missing,
    };
    match shown(&of) {
        Some(text) => text,
        None => String::new(),
    }
}

/// Whether two shapes are one.
#[verus_spec(r =>
    ensures
        r == (a == b),
)]
fn same_shape(a: Shape, b: Shape) -> bool {
    matches!(
        (a, b),
        (Shape::Whole, Shape::Whole)
            | (Shape::Prefix, Shape::Prefix)
            | (Shape::Suffix, Shape::Suffix)
            | (Shape::Contains, Shape::Contains)
            | (Shape::Glob, Shape::Glob)
    )
}

/// The shape of a text or a number, as the operator of all of them writes it, and the constant.
#[verus_spec(r =>
    requires
        sound(*of),
        sort_of(what(*of)) is Texts,
        shape is Glob || shape_of(*of) == shape,
    ensures
        exists|v: Value| #[trigger] constant_is(r, v) && written_as(v, what(*of), shape),
)]
fn text_or_number(of: &Made, shape: Shape) -> Term {
    match of {
        Made::Text(p) => {
            if let Shape::Glob = shape {
                let text = p.glob();
                let r = Term::text(&text);
                proof! { assert(constant_is(r, Value::Str(text@)) && written_as(Value::Str(text@), what(*of), shape)); }
                r
            } else {
                let (_, text) = p.shape();
                let r = Term::text(text);
                proof! { assert(constant_is(r, Value::Str(text@)) && written_as(Value::Str(text@), what(*of), shape)); }
                r
            }
        }
        Made::Number(n) => {
            if let Shape::Glob = shape {
                let text = Pattern::plain(&as_shown(n)).glob();
                let r = Term::text(&text);
                proof! { assert(constant_is(r, Value::Str(text@)) && written_as(Value::Str(text@), what(*of), shape)); }
                r
            } else {
                let r = number(n);
                proof! { assert(constant_is(r, number_of(*n)) && written_as(number_of(*n), what(*of), shape)); }
                r
            }
        }
        _ => {
            let r = Term::text("");
            proof! {
                reveal_strlit("");
                assert(constant_is(r, Value::Str(""@)));
                assert(itself(""@) =~= Seq::empty());
                assert(shown_as(Seq::empty()) =~= ""@);
            }
            r
        }
    }
}

verus! {

/// Whether some values are read as they should be.
pub(super) open spec fn all_sound(all: Seq<Made>) -> bool {
    forall|i: int| 0 <= i < all.len() ==> sound(#[trigger] all[i])
}

/// One more value: it is one more of its kind, or none.
proof fn lemma_one_more(all: Seq<Made>, n: int, sort: Sort)
    requires
        0 <= n < all.len(),
    ensures
        picked(all.take(n + 1), sort) == if sort_of(what(all[n])) == sort {
            picked(all.take(n), sort).push(what(all[n]))
        } else {
            picked(all.take(n), sort)
        },
{
    assert(all.take(n + 1).drop_last() =~= all.take(n));
    assert(all.take(n + 1).last() == all[n]);
}

/// Whether a term stands for a thing of a kind, under the operator of a shape where it is a text.
spec fn is_written(term: Term, of: What, sort: Sort, shape: Shape) -> bool {
    match sort {
        Sort::Texts => exists|v: Value| #[trigger] constant_is(term, v) && written_as(v, of, shape),
        Sort::Patterns(_) => of matches What::Pattern(r) && constant_is(term, Value::Str(r.pattern)),
        Sort::Networks => of matches What::Network(n) && constant_is(term, Value::Str(n)),
        _ => false,
    }
}

/// Whether one operator says all the texts and numbers of some values.
spec fn one_shape(all: Seq<Made>, shape: Shape) -> bool {
    shape is Glob || forall|i: int| 0 <= i < all.len() && sort_of(what(#[trigger] all[i])) is Texts ==> shape_of(all[i]) == shape
}

} // verus!

/// Whether a value is of a kind.
#[verus_spec(r =>
    requires
        sound(*of),
    ensures
        r == (sort_of(what(*of)) == sort(kind)),
)]
pub(super) fn is_a(of: &Made, kind: Kind) -> bool {
    match (of, kind) {
        (Made::Null, Kind::Null) | (Made::Number(_) | Made::Encoded(..), Kind::Texts) | (Made::Network(_), Kind::Networks) => true,
        (Made::Text(p), Kind::Empty) => {
            let r = p.is_empty();
            proof! { assert(p.syms().len() == 0 || !(sort_of(what(*of)) is Empty)); }
            r
        }
        (Made::Text(p), Kind::Texts) => !p.is_empty(),
        (Made::Regex(r), Kind::Patterns(f)) => {
            r.any_case == f.any_case && r.lines == f.lines && r.dots == f.dots && r.spaced == f.spaced && r.anchored == f.anchored
        }
        (Made::Field(_, a, b), Kind::Others(before, after)) => *a == before && *b == after,
        _ => false,
    }
}

/// The operator that compares every one of the texts.
#[verus_spec(r =>
    requires
        all_sound(all@),
    ensures
        one_shape(all@, r),
)]
fn shape_in(all: &[Made]) -> Shape {
    let mut one: Option<Shape> = None;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            forall|i: int| 0 <= i < n && sort_of(what(#[trigger] all@[i])) is Texts ==> one == Some(shape_of(all@[i])),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        if is_a(&all[n], Kind::Texts) {
            let shape = match &all[n] {
                Made::Text(p) => p.shape().0,
                _ => Shape::Whole,
            };
            match one {
                Some(before) => {
                    if !same_shape(before, shape) {
                        return Shape::Glob;
                    }
                }
                None => one = Some(shape),
            }
        }
        n += 1;
    }
    match one {
        Some(shape) => shape,
        None => Shape::Whole,
    }
}

/// Whether how letter case is ignored can change what one of the texts matches.
#[verus_spec(r =>
    requires
        all_sound(all@),
    ensures
        r == exists|i: int| 0 <= i < all@.len() && sort_of(what(#[trigger] all@[i])) is Texts && has_case(what(all@[i])),
)]
fn case_in(all: &[Made]) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            forall|i: int| 0 <= i < n ==> !(sort_of(what(#[trigger] all@[i])) is Texts && has_case(what(all@[i]))),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        if is_a(&all[n], Kind::Texts) {
            let cased = match &all[n] {
                Made::Text(p) => p.has_case(),
                Made::Number(Scalar::Real(_)) => true,
                _ => false,
            };
            if cased {
                proof! { assert(has_case(what(all@[n as int]))); }
                return true;
            }
        }
        n += 1;
    }
    false
}

/// The constant of a value of a kind.
#[verus_spec(r =>
    requires
        sound(*of),
        sort_of(what(*of)) == sort(kind),
        kind is Texts || kind is Patterns || kind is Networks,
        kind is Texts ==> shape is Glob || shape_of(*of) == shape,
    ensures
        is_written(r, what(*of), sort(kind), shape),
)]
fn constant_of(of: &Made, kind: Kind, shape: Shape) -> Term {
    let text = match of {
        Made::Regex(r) => &r.pattern,
        Made::Network(n) => n,
        _ => return text_or_number(of, shape),
    };
    let r = Term::text(text);
    proof! { assert(constant_is(r, Value::Str(text@))); }
    r
}

/// The constants of the values of a kind.
#[verus_spec(r =>
    requires
        all_sound(all@),
        kind is Texts || kind is Patterns || kind is Networks,
        kind is Texts ==> one_shape(all@, shape),
    ensures
        r@.len() == picked(all@, sort(kind)).len(),
        forall|i: int| 0 <= i < r@.len() ==> is_written(#[trigger] r@[i], picked(all@, sort(kind))[i], sort(kind), shape),
)]
fn constants(all: &[Made], kind: Kind, shape: Shape) -> Vec<Term> {
    let mut out = Vec::new();
    let mut n = 0;
    proof! { assert(all@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            all_sound(all@),
            kind is Texts || kind is Patterns || kind is Networks,
            kind is Texts ==> one_shape(all@, shape),
            out@.len() == picked(all@.take(n as int), sort(kind)).len(),
            forall|i: int| 0 <= i < out@.len() ==> is_written(#[trigger] out@[i], picked(all@.take(n as int), sort(kind))[i], sort(kind), shape),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { lemma_one_more(all@, n as int, sort(kind)); }
        if is_a(&all[n], kind) {
            out.push(constant_of(&all[n], kind, shape));
        }
        n += 1;
    }
    proof! { assert(all@.take(n as int) =~= all@); }
    out
}
