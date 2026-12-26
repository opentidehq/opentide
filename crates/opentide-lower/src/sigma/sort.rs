//! What a field is compared with, by kind: one test for all that one operator compares.
//!
//! What is proved: the test of a kind comes to what `meaning` says of the things of that kind.
use opentide_mir::{Value as Known, as_text as shown};
use opentide_sigma::rule::Scalar;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::as_one;
#[cfg(verus_keep_ghost)]
use super::like::{lemma_shape, shape_holds};
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Says, Several, Sort, What, answer, any_case, any_case_of_one, as_syms, asks,
    case_of, compared, flags_of, has_case, is_like, itself, like, matching, number_of, of_sort,
    one_says, some, sort_of, tested, within,
};
use super::test::ask;
#[cfg(verus_keep_ghost)]
use super::test::{
    asks_so, constant_is, converts, lemma_over, lemma_tested, listed_as, one_of, stands,
};
use super::unknown;
use super::value::{Pattern, Shape};
#[cfg(verus_keep_ghost)]
use super::value::{lemma_shown, shaped, shown_as};
use super::what::Made;
#[cfg(verus_keep_ghost)]
use super::what::{among, are, sound, what};
#[cfg(verus_keep_ghost)]
use crate::form::Unknown;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Constant, Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{Reads as _, case_says, lemma_several, op_says, opens, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_open_comes, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::lemma_constant_is;
#[cfg(verus_keep_ghost)]
use crate::told::worth;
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
use opentide_semantics::text::{Asks, fold, glob, pieces};
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Text, Value, key, one};

/// How a regular expression is read beside its pattern.
#[verus_verify]
#[derive(Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "the flags of a regular expression"
)]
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
        forall|i: int|
            0 <= i < picked(all, sort).len() ==> sort_of(#[trigger] picked(all, sort)[i]) == sort
                && among(all, picked(all, sort)[i]),
        forall|w: What| #[trigger]
            among(all, w) && sort_of(w) == sort ==> exists|i: int|
                0 <= i < picked(all, sort).len() && w == #[trigger] picked(all, sort)[i],
    decreases all.len(),
{
    if all.len() > 0 {
        let (less, last) = (all.drop_last(), all.last());
        let (before, after) = (picked(less, sort), picked(all, sort));
        lemma_picked(less, sort);
        assert forall|i: int| 0 <= i < after.len() implies sort_of(#[trigger] after[i]) == sort
            && among(all, after[i]) by {
            if i < before.len() {
                assert(before[i] == after[i]);
                let k = choose|k: int| 0 <= k < less.len() && what(#[trigger] less[k]) == before[i];
                assert(all[k] == less[k]);
            } else {
                assert(all[all.len() - 1] == last);
            }
        }
        assert forall|w: What| #[trigger] among(all, w) && sort_of(w) == sort implies exists|i: int|

            0 <= i < after.len() && w == #[trigger] after[i] by {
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
pub(super) proof fn lemma_set(all: Seq<Made>, set: Several, sort: Sort)
    requires
        are(all, set),
    ensures
        listed_as(picked(all, sort), of_sort(set, sort)),
{
    lemma_picked(all, sort);
    let (of, group) = (picked(all, sort), of_sort(set, sort));
    assert forall|w: What| #[trigger] group(w) implies exists|i: int|
        0 <= i < of.len() && w == #[trigger] of[i] by {
        assert(set(w));
        assert(among(all, w));
    }
    assert forall|i: int| 0 <= i < of.len() implies group(#[trigger] of[i]) by {
        assert(among(all, of[i]));
        assert(set(of[i]));
    }
}

/// Whether a predicate of a field comes to what the meaning says of the things of a kind.
pub(super) open spec fn says_kind(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    sort: Sort,
    exact: bool,
    dialect: Dialect,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v)
            && #[trigger] are(all, set) ==> may_be(
            w,
            r,
            at,
            only(#[trigger] compared(q, v, set, sort, exact)),
        )
}

/// How a text or a number is compared.
pub(super) open spec fn shape_of(of: Made) -> Shape {
    match of {
        Made::Text(p) => p.shape_is(),
        _ => Shape::Whole,
    }
}

/// Whether a constant of a test stands for a text or a number under the operator of a shape.
pub(super) open spec fn written_as(v: Value, of: What, shape: Shape) -> bool {
    &&& !(v is List)
    &&& as_text(v) matches Some(t) && if shape is Glob {
        t == shown_as(as_syms(of))
    } else {
        as_syms(of) == shaped(shape, t)
    }
}

/// Whether an operator is that of a shape.
pub(super) open spec fn is_shape(op: Op, shape: Shape) -> bool {
    match shape {
        Shape::Whole => op is Eq,
        Shape::Prefix => op is Prefix,
        Shape::Suffix => op is Suffix,
        Shape::Contains => op is Contains,
        Shape::Glob => op matches Op::Glob(_, w) && w is StarMark,
    }
}

/// Whether the letter case of an operator is taken as this.
pub(super) open spec fn cased_as(q: Asked, op: Op, case: Case) -> bool {
    forall|c: means::Choice<Case>| #[trigger] case_says(op, c) ==> taken(q.env, c) == case
}

/// A test of texts compares one value with a constant as two texts, where the value has one.
pub(super) proof fn lemma_texts(
    q: Asked,
    own: Map<Text, Text>,
    t: means::Test,
    a: Value,
    v: Value,
    b: Text,
)
    requires
        t.convert == Some(means::Choice::Set(As::Str)),
        t.op is Eq || t.op is Prefix || t.op is Suffix || t.op is Contains || t.op is Glob
            || t.op is Regex,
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
proof fn lemma_shape_says(
    q: Asked,
    own: Map<Text, Text>,
    op: Op,
    o: means::Op,
    of: What,
    shape: Shape,
    case: Case,
    text: Text,
    b: Text,
)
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
    // How a value and a glob are read is the lemmas' to say: in view here, both are unrolled.
    hide(shown_as);
    hide(shaped);
    hide(asks);
    hide(glob);
    hide(pieces);
    reveal(on_texts);
    if shape is Glob {
        Wildcards::StarMark.lemma_reads();
        lemma_shown(as_syms(of), case);
    } else {
        lemma_shape(shape, text, b, case);
    }
}

/// The operator of a shape says of a constant what the meaning does of the thing.
pub(super) proof fn lemma_like(
    q: Asked,
    own: Map<Text, Text>,
    op: Op,
    v: Value,
    of: What,
    shape: Shape,
    case: Case,
)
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
    assert forall|t: means::Test, a: Value|
        converts(t, Some(As::Str)) && op_says(op, t.op) && case_says(
            op,
            t.case,
        ) implies #[trigger] compare(q.env, own, t, a, v) == like(case)(a, of) by {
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
pub(super) fn number(of: &Scalar) -> Term {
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
#[expect(
    clippy::manual_unwrap_or_default,
    reason = "the prover has no contract for `unwrap_or_default`"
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
pub(super) proof fn lemma_one_more(all: Seq<Made>, n: int, sort: Sort)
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
pub(super) open spec fn is_written(term: Term, of: What, sort: Sort, shape: Shape) -> bool {
    match sort {
        Sort::Texts => exists|v: Value| #[trigger] constant_is(term, v) && written_as(v, of, shape),
        Sort::Patterns(_) => of matches What::Pattern(r) && constant_is(
            term,
            Value::Str(r.pattern),
        ),
        Sort::Networks => of matches What::Network(n) && constant_is(term, Value::Str(n)),
        _ => false,
    }
}

/// Whether one operator says all the texts and numbers of some values.
pub(super) open spec fn one_shape(all: Seq<Made>, shape: Shape) -> bool {
    shape is Glob || forall|i: int|
        0 <= i < all.len() && sort_of(what(#[trigger] all[i])) is Texts ==> shape_of(all[i])
            == shape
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
        (Made::Null, Kind::Null)
        | (Made::Number(_) | Made::Encoded(..), Kind::Texts)
        | (Made::Network(_), Kind::Networks) => true,
        (Made::Text(p), Kind::Empty) => {
            let r = p.is_empty();
            proof! { assert(p.syms().len() == 0 || !(sort_of(what(*of)) is Empty)); }
            r
        }
        (Made::Text(p), Kind::Texts) => !p.is_empty(),
        (Made::Regex(r), Kind::Patterns(f)) => {
            r.any_case == f.any_case
                && r.lines == f.lines
                && r.dots == f.dots
                && r.spaced == f.spaced
                && r.anchored == f.anchored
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
pub(super) fn shape_in(all: &[Made]) -> Shape {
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
pub(super) fn case_in(all: &[Made]) -> bool {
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
    with
        Ghost(kind): Ghost<Kind>,
    requires
        sound(*of),
        sort_of(what(*of)) == sort(kind),
        kind is Texts || kind is Patterns || kind is Networks,
        kind is Texts ==> shape is Glob || shape_of(*of) == shape,
    ensures
        is_written(r, what(*of), sort(kind), shape),
)]
fn constant_of(of: &Made, shape: Shape) -> Term {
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
pub(super) fn constants(all: &[Made], kind: Kind, shape: Shape) -> Vec<Term> {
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
            proof_with!(Ghost(kind));
            let one = constant_of(&all[n], shape);
            out.push(one);
        }
        n += 1;
    }
    proof! { assert(all@.take(n as int) =~= all@); }
    out
}

verus! {

/// The value of such a term.
pub(super) open spec fn value_for(term: Term, of: What, sort: Sort, shape: Shape) -> Value {
    match (sort, of) {
        (Sort::Patterns(_), What::Pattern(r)) => Value::Str(r.pattern),
        (Sort::Networks, What::Network(n)) => Value::Str(n),
        _ => choose|v: Value| #[trigger] constant_is(term, v) && written_as(v, of, shape),
    }
}

/// Whether an operator says of every constant of a kind what the meaning does.
spec fn all_stand(
    q: Asked,
    own: Map<Text, Text>,
    op: Op,
    to: Option<As>,
    sort: Sort,
    shape: Shape,
    holds: Says,
) -> bool {
    forall|term: Term, of: What| #[trigger]
        is_written(term, of, sort, shape) && sort_of(of) == sort ==> stands(
            q,
            own,
            op,
            to,
            value_for(term, of, sort, shape),
            of,
            holds,
        )
}

/// The test of a kind comes to what the meaning says of the things of that kind.
proof fn lemma_kind(
    q: Asked,
    w: World,
    r: Predicate,
    subject: Term,
    op: Op,
    terms: Seq<Term>,
    to: Option<As>,
    at: Scope,
    v: Value,
    all: Seq<Made>,
    set: Several,
    sort: Sort,
    shape: Shape,
    holds: Says,
)
    requires
        w.env == q.env,
        as_one(w, subject, at, v),
        are(all, set),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> asks_so(p, subject, op, terms, to, false),
        sort is Texts || sort is Patterns || sort is Networks,
        terms.len() == picked(all, sort).len(),
        terms.len() > 0,
        forall|i: int|
            0 <= i < terms.len() ==> is_written(
                #[trigger] terms[i],
                picked(all, sort)[i],
                sort,
                shape,
            ),
        all_stand(q, w.module.tokenizers, op, to, sort, shape, holds),
    ensures
        may_be(w, r, at, only(tested(q, v, of_sort(set, sort), holds))),
{
    hide(stands);
    let of = picked(all, sort);
    let values = Seq::new(terms.len(), |i: int| value_for(terms[i], of[i], sort, shape));
    lemma_set(all, set, sort);
    lemma_picked(all, sort);
    assert forall|i: int| 0 <= i < terms.len() implies constant_is(#[trigger] terms[i], values[i])
        && !(values[i] is List) && stands(
        q,
        w.module.tokenizers,
        op,
        to,
        values[i],
        of[i],
        holds,
    ) by {
        assert(is_written(terms[i], of[i], sort, shape));
        assert(sort_of(of[i]) == sort);
    }
    lemma_tested(q, w, r, subject, op, terms, to, at, v, values, of, of_sort(set, sort), holds);
}

/// The letter case of the texts.
proof fn lemma_case_of(q: Asked, all: Seq<Made>, set: Several, exact: bool)
    requires
        are(all, set),
    ensures
        case_of(q, of_sort(set, Sort::Texts), exact) == if !exact && exists|i: int|
            0 <= i < all.len() && sort_of(what(#[trigger] all[i])) is Texts && has_case(
                what(all[i]),
            ) {
            any_case(q)
        } else {
            Case::Exact
        },
{
    let group = of_sort(set, Sort::Texts);
    if exists|w: What| #[trigger] group(w) && has_case(w) {
        let w = choose|w: What| #[trigger] group(w) && has_case(w);
        assert(set(w));
        assert(among(all, w));
        let i = choose|i: int| 0 <= i < all.len() && what(#[trigger] all[i]) == w;
        assert(sort_of(what(all[i])) is Texts && has_case(what(all[i])));
    }
    if exists|i: int|
        0 <= i < all.len() && sort_of(what(#[trigger] all[i])) is Texts && has_case(what(all[i])) {
        let i = choose|i: int|
            0 <= i < all.len() && sort_of(what(#[trigger] all[i])) is Texts && has_case(
                what(all[i]),
            );
        assert(among(all, what(all[i])));
        assert(set(what(all[i])));
        assert(group(what(all[i])));
    }
}

} // verus!

verus! {

/// The letter case where it is ignored, and where it is not.
pub(super) open spec fn case_when(q: Asked, ignored: bool) -> Case {
    if ignored {
        any_case(q)
    } else {
        Case::Exact
    }
}

} // verus!

/// The operator of a shape.
#[verus_spec(r =>
    ensures
        is_shape(r, shape),
        forall|q: Asked| #[trigger] cased_as(q, r, case_when(q, ignored)),
)]
pub(super) fn operator(shape: Shape, ignored: bool) -> Op {
    let case = letter_case(ignored, false);
    match shape {
        Shape::Whole if ignored => Op::Eq(Some(case)),
        Shape::Whole => Op::Eq(None),
        Shape::Prefix => Op::Prefix(case),
        Shape::Suffix => Op::Suffix(case),
        Shape::Contains => Op::Contains(case),
        Shape::Glob => Op::Glob(case, Wildcards::StarMark),
    }
}

/// The test of the texts and numbers.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, Sort::Texts).len() > 0,
    ensures
        forall|dialect: Dialect| #[trigger] says_kind(r, subject, all@, Sort::Texts, exact, dialect),
)]
pub(super) fn texts(subject: Term, all: &[Made], exact: bool) -> Predicate {
    let shape = shape_in(all);
    let ignored = !exact && case_in(all);
    let op = operator(shape, ignored);
    let terms = constants(all, Kind::Texts, shape);
    proof_decl! { let ghost (op_is, terms_are) = (op, terms@); }
    let r = ask(subject, op, terms, Some(As::Str), false);
    proof! {
        assert forall|dialect: Dialect| #[trigger] says_kind(r, subject, all@, Sort::Texts, exact, dialect) by {
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
            w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Texts, exact))) by {
            let case = case_when(q, ignored);
            lemma_case_of(q, all@, set, exact);
            assert(cased_as(q, op_is, case));
            let own = w.module.tokenizers;
            assert forall|term: Term, of: What| #[trigger] is_written(term, of, Sort::Texts, shape) && sort_of(of) is Texts implies stands(q, own, op_is, Some(As::Str), value_for(term, of, Sort::Texts, shape), of, like(case)) by {
                lemma_like(q, own, op_is, value_for(term, of, Sort::Texts, shape), of, shape, case);
            }
            lemma_kind(q, w, r, subject, op_is, terms_are, Some(As::Str), at, v, all@, set, Sort::Texts, shape, like(case));
        }
        }
    }
    r
}

/// The test of the networks.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, Sort::Networks).len() > 0,
    ensures
        forall|dialect: Dialect, exact: bool| #[trigger] says_kind(r, subject, all@, Sort::Networks, exact, dialect),
)]
pub(super) fn networks(subject: Term, all: &[Made]) -> Predicate {
    let terms = constants(all, Kind::Networks, Shape::Whole);
    proof_decl! { let ghost terms_are = terms@; }
    let r = ask(subject, Op::Cidr, terms, None, false);
    proof! {
        assert forall|dialect: Dialect, exact: bool| #[trigger] says_kind(r, subject, all@, Sort::Networks, exact, dialect) by {
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
            w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] compared(q, v, set, Sort::Networks, exact))) by {
            lemma_kind(q, w, r, subject, Op::Cidr, terms_are, None, at, v, all@, set, Sort::Networks, Shape::Whole, within());
        }
        }
    }
    r
}

/// The flags of a regular expression, as a module writes them.
#[verus_spec(r =>
    ensures
        r@ == flags_of(read_with(f, Seq::empty())),
)]
fn written_flags(f: Flags) -> &'static str {
    proof! {
        reveal_strlit("");
        reveal_strlit("s");
        reveal_strlit("m");
        reveal_strlit("x");
        reveal_strlit("sm");
        reveal_strlit("sx");
        reveal_strlit("mx");
        reveal_strlit("smx");
    }
    let r = match (f.dots, f.lines, f.spaced) {
        (false, false, false) => "",
        (true, false, false) => "s",
        (false, true, false) => "m",
        (true, true, false) => "sm",
        (false, false, true) => "x",
        (true, false, true) => "sx",
        (false, true, true) => "mx",
        (true, true, true) => "smx",
    };
    proof! { assert(r@ =~= flags_of(read_with(f, Seq::empty()))); }
    r
}

verus! {

/// A regular expression matches as much of a text as it is asked to.
pub(super) open spec fn matching_over(q: Asked, span: Span) -> Says {
    |v: Value, of: What|
        match of {
            What::Pattern(r) => meaning::matches_over(
                q,
                v,
                r,
                if span is Whole {
                    Asks::Whole
                } else {
                    Asks::Part
                },
            ),
            _ => Truth::Unknown,
        }
}

/// A test of a regular expression says what the meaning does.
proof fn lemma_matching(q: Asked, own: Map<Text, Text>, op: Op, f: Flags, pattern: Text, span: Span)
    requires
        op matches Op::Regex(case, dialect, flags, over) && flags@ == flags_of(
            read_with(f, Seq::empty()),
        ) && dialect == q.regex && over == span,
        span is Part || span is Whole,
        cased_as(
            q,
            op,
            if f.any_case {
                any_case_of_one(q)
            } else {
                Case::Exact
            },
        ),
    ensures
        stands(
            q,
            own,
            op,
            Some(As::Str),
            Value::Str(pattern),
            What::Pattern(read_with(f, pattern)),
            matching_over(q, span),
        ),
{
    hide(compare);
    reveal(on_texts);
    q.regex.lemma_reads();
    span.lemma_reads();
    let v = Value::Str(pattern);
    assert forall|t: means::Test, a: Value|
        converts(t, Some(As::Str)) && op_says(op, t.op) && case_says(
            op,
            t.case,
        ) implies #[trigger] compare(q.env, own, t, a, v) == matching_over(q, span)(
        a,
        What::Pattern(read_with(f, pattern)),
    ) by {
        lemma_texts(q, own, t, a, v, pattern);
    }
}

/// Where the product's answer for the span is that, a test of so much is what the meaning says.
proof fn lemma_span(q: Asked, v: Value, of: Several, f: Flags, span: Span)
    requires
        span is Whole <==> !f.anchored && answer(q, "regex_span"@, 2) == 1,
        forall|w: What| #[trigger] of(w) ==> sort_of(w) == sort(Kind::Patterns(f)),
    ensures
        tested(q, v, of, matching_over(q, span)) == tested(q, v, of, matching(q)),
{
    let (a, b) = (one_says(of, matching_over(q, span)), one_says(of, matching(q)));
    assert forall|x: Value| #[trigger] a(x) == b(x) by {
        assert forall|w: What| #[trigger] of(w) implies matching_over(q, span)(x, w) == matching(q)(
            x,
            w,
        ) by {
            assert(sort_of(w) == sort(Kind::Patterns(f)));
        }
        lemma_alike(of, |w: What| matching_over(q, span)(x, w), |w: What| matching(q)(x, w));
    }
    lemma_over(q, v, a, b);
}

/// What is said of each of some things alike is said of one of them alike.
pub(super) proof fn lemma_alike<A>(
    of: spec_fn(A) -> bool,
    a: spec_fn(A) -> Truth,
    b: spec_fn(A) -> Truth,
)
    requires
        forall|x: A| #[trigger] of(x) ==> a(x) == b(x),
    ensures
        some(of, a) == some(of, b),
{
    if exists|x: A| #[trigger] of(x) && a(x) is True {
        let x = choose|x: A| #[trigger] of(x) && a(x) is True;
        assert(of(x) && b(x) is True);
    }
    if exists|x: A| #[trigger] of(x) && b(x) is True {
        let x = choose|x: A| #[trigger] of(x) && b(x) is True;
        assert(of(x) && a(x) is True);
    }
    if exists|x: A| #[trigger] of(x) && a(x) is Unknown {
        let x = choose|x: A| #[trigger] of(x) && a(x) is Unknown;
        assert(of(x) && b(x) is Unknown);
    }
    if exists|x: A| #[trigger] of(x) && b(x) is Unknown {
        let x = choose|x: A| #[trigger] of(x) && b(x) is Unknown;
        assert(of(x) && a(x) is Unknown);
    }
}

} // verus!

verus! {

/// Whether a test comes to what the regular expressions with some flags say, where they match so
/// much of a text.
#[verifier::opaque]
spec fn says_over(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    f: Flags,
    dialect: Dialect,
    span: Span,
) -> bool {
    forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v)
            && #[trigger] are(all, set) ==> may_be(
            w,
            r,
            at,
            only(
                #[trigger] tested(
                    q,
                    v,
                    of_sort(set, sort(Kind::Patterns(f))),
                    matching_over(q, span),
                ),
            ),
        )
}

} // verus!

/// The test of the regular expressions with some flags, which match so much of a text.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, sort(Kind::Patterns(f))).len() > 0,
        span is Part || span is Whole,
    ensures
        says_over(r, subject, all@, f, dialect, span),
)]
fn patterns_over(subject: Term, all: &[Made], f: Flags, dialect: Dialect, span: Span) -> Predicate {
    let kind = Kind::Patterns(f);
    let op = Op::Regex(
        letter_case(f.any_case, true),
        dialect,
        written_flags(f),
        span,
    );
    let terms = constants(all, kind, Shape::Whole);
    proof_decl! { let ghost (op_is, terms_are) = (op, terms@); }
    let r = ask(subject, op, terms, Some(As::Str), false);
    proof! {
        reveal(says_over);
        let sort = sort(kind);
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
            w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] tested(q, v, of_sort(set, sort), matching_over(q, span)))) by {
            let own = w.module.tokenizers;
            assert(cased_as(q, op_is, if f.any_case { any_case_of_one(q) } else { Case::Exact }));
            assert forall|term: Term, of: What| #[trigger] is_written(term, of, sort, Shape::Whole) && sort_of(of) == sort implies stands(q, own, op_is, Some(As::Str), value_for(term, of, sort, Shape::Whole), of, matching_over(q, span)) by {
                let r = of->Pattern_0;
                assert(r == read_with(f, r.pattern));
                lemma_matching(q, own, op_is, f, r.pattern, span);
            }
            lemma_kind(q, w, r, subject, op_is, terms_are, Some(As::Str), at, v, all@, set, sort, Shape::Whole, matching_over(q, span));
        }
    }
    r
}

verus! {

/// Whether two terms are written alike, so that what one is worth the other is.
pub(super) proof fn lemma_again(w: World, a: Term, b: Term, at: Scope, v: Value)
    requires
        a.formal() == b.formal(),
        as_one(w, a, at, v),
    ensures
        as_one(w, b, at, v),
{
    let u = choose|u: Value| #[trigger]
        worth(w, a, at, u) && one(u) == one(v) && meaning::is_there(u) == meaning::is_there(v);
    assert(worth(w, b, at, u));
}

/// One of two predicates comes to what the product's answer picks.
pub(super) proof fn lemma_either(
    q: Asked,
    w: World,
    r: Predicate,
    why: Unknown,
    name: Text,
    first: Predicate,
    other: Predicate,
    at: Scope,
    a: Truth,
    b: Truth,
)
    requires
        w.env == q.env,
        why.name() == "sigma:"@ + name,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        may_be(w, first, at, only(a)),
        may_be(w, other, at, only(b)),
    ensures
        may_be(
            w,
            r,
            at,
            only(
                if answer(q, name, 2) == 0 {
                    a
                } else {
                    b
                },
            ),
        ),
{
    // What a part may come to is said of whatever is read of it, and so is what `r` is: with all
    // three in view the prover reads candidates out of candidates and does not end.
    hide(may_be);
    let taken = only(
        if answer(q, name, 2) == 0 {
            a
        } else {
            b
        },
    );
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(
        w,
        p,
        at,
        taken,
    ) by {
        let open = p->Open_0;
        let of = open.candidates->0;
        lemma_read_comes(w, first, at, only(a), of[0]);
        lemma_read_comes(w, other, at, only(b), of[1]);
        let may = seq![only(a), only(b)];
        assert(comes_to(w, of[0], at, may[0]));
        assert(comes_to(w, of[1], at, may[1]));
        lemma_open_comes(w, open, at, may);
    }
    lemma_all_come(w, r, at, taken);
}

/// What a predicate may come to is what whatever is read of it may.
pub(super) proof fn lemma_read_comes(
    w: World,
    of: Predicate,
    at: Scope,
    may: crate::told::exact::May,
    p: means::Predicate,
)
    requires
        may_be(w, of, at, may),
        says(of.formal(), p),
    ensures
        comes_to(w, p, at, may),
{
}

/// And the other way about.
pub(super) proof fn lemma_all_come(w: World, of: Predicate, at: Scope, may: crate::told::exact::May)
    requires
        forall|p: means::Predicate| #[trigger] says(of.formal(), p) ==> comes_to(w, p, at, may),
    ensures
        may_be(w, of, at, may),
{
}

/// What the meaning says of the regular expressions with some flags, by how much is matched.
proof fn lemma_compared(q: Asked, v: Value, set: Several, f: Flags, exact: bool, span: Span)
    requires
        span is Whole <==> !f.anchored && answer(q, "regex_span"@, 2) == 1,
    ensures
        compared(q, v, set, sort(Kind::Patterns(f)), exact) == tested(
            q,
            v,
            of_sort(set, sort(Kind::Patterns(f))),
            matching_over(q, span),
        ),
{
    hide(tested);
    hide(matching);
    hide(matching_over);
    hide(meaning::as_other);
    hide(meaning::absent_or_empty);
    hide(meaning::undecided);
    hide(case_of);
    hide(like);
    let (kind, of) = (sort(Kind::Patterns(f)), of_sort(set, sort(Kind::Patterns(f))));
    assert forall|w: What| #[trigger] of(w) implies sort_of(w) == kind by {}
    lemma_span(q, v, of, f, span);
    assert(kind is Patterns);
}

/// Where the rule says how much is matched, that is it.
proof fn lemma_anchored(
    r: Predicate,
    subject: Term,
    all: Seq<Made>,
    f: Flags,
    dialect: Dialect,
    exact: bool,
)
    requires
        f.anchored,
        says_over(r, subject, all, f, dialect, Span::Part),
    ensures
        says_kind(r, subject, all, sort(Kind::Patterns(f)), exact, dialect),
{
    hide(compared);
    hide(tested);
    hide(of_sort);
    hide(matching_over);
    hide(may_be);
    hide(as_one);
    hide(are);
    reveal(says_over);
    let sort = sort(Kind::Patterns(f));
    assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v)
            && #[trigger] are(all, set) implies may_be(
        w,
        r,
        at,
        only(#[trigger] compared(q, v, set, sort, exact)),
    ) by {
        lemma_compared(q, v, set, f, exact, Span::Part);
        assert(may_be(
            w,
            r,
            at,
            only(tested(q, v, of_sort(set, sort), matching_over(q, Span::Part))),
        ));
    }
}

/// And where it does not, the product's answer picks.
proof fn lemma_open_span(
    r: Predicate,
    first: Predicate,
    other: Predicate,
    why: Unknown,
    subject: Term,
    all: Seq<Made>,
    f: Flags,
    dialect: Dialect,
    exact: bool,
)
    requires
        !f.anchored,
        why.name() == "sigma:"@ + "regex_span"@,
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                first.formal(),
                other.formal(),
            )),
        says_over(first, subject, all, f, dialect, Span::Part),
        says_over(other, subject, all, f, dialect, Span::Whole),
    ensures
        says_kind(r, subject, all, sort(Kind::Patterns(f)), exact, dialect),
{
    hide(compared);
    hide(tested);
    hide(of_sort);
    hide(matching_over);
    hide(may_be);
    hide(as_one);
    hide(are);
    reveal(says_over);
    let sort = sort(Kind::Patterns(f));
    assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, subject, at, v)
            && #[trigger] are(all, set) implies may_be(
        w,
        r,
        at,
        only(#[trigger] compared(q, v, set, sort, exact)),
    ) by {
        let of = of_sort(set, sort);
        let (part, whole) = (
            tested(q, v, of, matching_over(q, Span::Part)),
            tested(q, v, of, matching_over(q, Span::Whole)),
        );
        assert(may_be(w, first, at, only(part)));
        assert(may_be(w, other, at, only(whole)));
        lemma_either(q, w, r, why, "regex_span"@, first, other, at, part, whole);
        lemma_compared(
            q,
            v,
            set,
            f,
            exact,
            if answer(q, "regex_span"@, 2) == 1 {
                Span::Whole
            } else {
                Span::Part
            },
        );
    }
}

/// What is said of a term is said of one that is written like it.
proof fn lemma_over_again(
    r: Predicate,
    a: Term,
    b: Term,
    all: Seq<Made>,
    f: Flags,
    dialect: Dialect,
    span: Span,
)
    requires
        a.formal() == b.formal(),
        says_over(r, a, all, f, dialect, span),
    ensures
        says_over(r, b, all, f, dialect, span),
{
    reveal(says_over);
    assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several|
        w.env == q.env && q.regex == dialect && #[trigger] as_one(w, b, at, v) && #[trigger] are(
            all,
            set,
        ) implies may_be(
        w,
        r,
        at,
        only(
            #[trigger] tested(q, v, of_sort(set, sort(Kind::Patterns(f))), matching_over(q, span)),
        ),
    ) by {
        lemma_again(w, b, a, at, v);
    }
}

} // verus!

/// The test of the regular expressions with some flags.
#[verus_spec(r =>
    requires
        all_sound(all@),
        picked(all@, sort(Kind::Patterns(f))).len() > 0,
    ensures
        forall|exact: bool| #[trigger] says_kind(r, subject, all@, sort(Kind::Patterns(f)), exact, dialect),
)]
pub(super) fn patterns(subject: Term, all: &[Made], f: Flags, dialect: Dialect) -> Predicate {
    let again = subject.again();
    let part = patterns_over(again, all, f, dialect, Span::Part);
    proof! { lemma_over_again(part, again, subject, all@, f, dialect, Span::Part); }
    if f.anchored {
        proof! {
            assert forall|exact: bool| #[trigger] says_kind(part, subject, all@, sort(Kind::Patterns(f)), exact, dialect) by {
                lemma_anchored(part, subject, all@, f, dialect, exact);
            }
        }
        return part;
    }
    let whole = patterns_over(subject, all, f, dialect, Span::Whole);
    proof_decl! { let ghost (first, other) = (part, whole); }
    let why = unknown("regex_span");
    let r = Predicate::open(&why, part, whole);
    proof! {
        assert forall|exact: bool| #[trigger] says_kind(r, subject, all@, sort(Kind::Patterns(f)), exact, dialect) by {
            lemma_open_span(r, first, other, why, subject, all@, f, dialect, exact);
        }
    }
    r
}
