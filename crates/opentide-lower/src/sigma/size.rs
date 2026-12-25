//! A field that is compared by size, and a part of the time that it holds: `lt`, `hour`.
//!
//! What is proved: the test comes to what `meaning` says, whether a product reads a field that
//! holds a number as a text as one or not.
use opentide_semantics::words::DatePart;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::column::as_one;
use super::column::part_in;
#[cfg(verus_keep_ghost)]
use super::meaning::{
    self, Asked, Several, What, answer, each_read, number_of, part_read, sizes, tested,
};
#[cfg(verus_keep_ghost)]
use super::modifier::Modifier;
use super::modifier::Size;
use super::sort::number;
#[cfg(verus_keep_ghost)]
use super::sort::{all_sound, lemma_again};
use super::test::ask;
#[cfg(verus_keep_ghost)]
use super::test::{asks_so, constant_is, converts, lemma_tested, listed_as, stands};
use super::unknown;
use super::what::Made;
#[cfg(verus_keep_ghost)]
use super::what::{among, are, what};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Op, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{case_says, each_says, op_says, says};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, lemma_open_comes, may_be, only};
use crate::words::As;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Truth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::{compare, conversion};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};

verus! {

/// Whether some values are all numbers.
pub(super) open spec fn all_numbers(all: Seq<Made>) -> bool {
    forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]) is Number
}

/// The operator of a comparison of size.
spec fn op_of(size: Option<Size>) -> Op {
    match size {
        None => Op::Eq(None),
        Some(Size::Lt) => Op::Lt,
        Some(Size::Le) => Op::Le,
        Some(Size::Gt) => Op::Gt,
        Some(Size::Ge) => Op::Ge,
    }
}

/// What both sides are converted to, by the product's answer.
spec fn to_of(how: int) -> Option<As> {
    if how == 0 {
        Some(As::Number)
    } else if how == 1 {
        Some(As::Auto)
    } else {
        None
    }
}

/// The operator says of a number what the meaning does.
proof fn lemma_size(q: Asked, own: Map<Text, Text>, size: Option<Size>, how: int, of: What)
    requires
        of matches What::Number(n) && (n is Int || n is Real),
    ensures
        stands(q, own, op_of(size), to_of(how), number_of(of->Number_0), of, sizes(size, how)),
{
    let (op, to, b) = (op_of(size), to_of(how), number_of(of->Number_0));
    assert forall|t: means::Test, a: Value| converts(t, to) && op_says(op, t.op) && case_says(op, t.case) implies #[trigger] compare(q.env, own, t, a, b) == sizes(size, how)(a, of) by {
        assert(taken(q.env, t.case) == Case::Exact);
        assert(conversion(t.op, to) == to);
        super::column::lemma_one_is_one(a);
    }
}

/// A test against numbers comes to what the meaning says.
proof fn lemma_sizes(q: Asked, w: World, r: Predicate, subject: Term, terms: Seq<Term>, size: Option<Size>, how: int, at: Scope, v: Value, all: Seq<Made>, set: Several)
    requires
        w.env == q.env,
        as_one(w, subject, at, v),
        are(all, set),
        all_numbers(all),
        all.len() > 0,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> asks_so(p, subject, op_of(size), terms, to_of(how), false),
        terms.len() == all.len(),
        forall|i: int| 0 <= i < all.len() ==> constant_is(#[trigger] terms[i], number_of(what(all[i])->Number_0)),
    ensures
        may_be(w, r, at, only(tested(q, v, set, sizes(size, how)))),
{
    hide(stands);
    let of = all.map_values(|m: Made| what(m));
    let values = all.map_values(|m: Made| number_of(what(m)->Number_0));
    assert(listed_as(of, set)) by {
        assert forall|x: What| #[trigger] set(x) implies exists|i: int| 0 <= i < of.len() && x == #[trigger] of[i] by {
            assert(among(all, x));
            let i = choose|i: int| 0 <= i < all.len() && what(#[trigger] all[i]) == x;
            assert(of[i] == x);
        }
        assert forall|i: int| 0 <= i < of.len() implies set(#[trigger] of[i]) by {
            assert(what(all[i]) == of[i]);
            assert(among(all, of[i]));
        }
    }
    assert forall|i: int| 0 <= i < values.len() implies stands(q, w.module.tokenizers, op_of(size), to_of(how), #[trigger] values[i], of[i], sizes(size, how)) by {
        assert(super::what::sound(all[i]) && all[i] is Number);
        lemma_size(q, w.module.tokenizers, size, how, of[i]);
    }
    assert forall|i: int| 0 <= i < values.len() implies !((#[trigger] values[i]) is List) by {
        assert(super::what::sound(all[i]) && all[i] is Number);
    }
    lemma_tested(q, w, r, subject, op_of(size), terms, to_of(how), at, v, values, of, set, sizes(size, how));
}

} // verus!

/// The operator of a comparison of size.
#[verus_spec(r =>
    ensures
        r == op_of(size),
)]
const fn operator(size: Option<Size>) -> Op {
    match size {
        None => Op::Eq(None),
        Some(Size::Lt) => Op::Lt,
        Some(Size::Le) => Op::Le,
        Some(Size::Gt) => Op::Gt,
        Some(Size::Ge) => Op::Ge,
    }
}

/// The numbers as constants.
#[verus_spec(r =>
    requires
        all_sound(all@),
        all_numbers(all@),
    ensures
        r@.len() == all@.len(),
        forall|i: int| 0 <= i < r@.len() ==> constant_is(#[trigger] r@[i], number_of(what(all@[i])->Number_0)),
)]
fn numbers(all: &[Made]) -> Vec<Term> {
    let mut out = Vec::new();
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all@.len(),
            out@.len() == n,
            all_sound(all@),
            all_numbers(all@),
            forall|i: int| 0 <= i < n ==> constant_is(#[trigger] out@[i], number_of(what(all@[i])->Number_0)),
        decreases all@.len() - n
    ))]
    while n < all.len() {
        proof! { assert(super::what::sound(all@[n as int]) && all@[n as int] is Number); }
        if let Made::Number(of) = &all[n] {
            out.push(number(of));
        }
        n += 1;
    }
    out
}

/// The comparison of a field with numbers, by size or with a part of its time.
#[verus_spec(r =>
    requires
        all_sound(all@),
        all_numbers(all@),
        all@.len() > 0,
    ensures
        forall|q: Asked, w: World, at: Scope, v: Value, set: Several, ms: Seq<Modifier>|
            w.env == q.env && meaning::size_in(ms) == size && meaning::part_in(ms) == part && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) ==> may_be(
                w,
                r,
                at,
                only(#[trigger] meaning::measured(q, v, set, ms)),
            ),
)]
pub(super) fn measured(
    subject: Term,
    all: &[Made],
    size: Option<Size>,
    part: Option<DatePart>,
) -> Predicate {
    if let Some(part) = part {
        let time = part_in(subject, part);
        let terms = numbers(all);
        proof_decl! { let ghost terms_are = terms@; }
        let r = ask(time, operator(size), terms, None, false);
        proof! {
            assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several, ms: Seq<Modifier>|
                w.env == q.env && meaning::size_in(ms) == size && meaning::part_in(ms) == Some(part) && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] meaning::measured(q, v, set, ms))) by {
                let read = each_read(v, part_read(q, part));
                assert(as_one(w, time, at, read));
                lemma_sizes(q, w, r, time, terms_are, size, 2, at, read, all@, set);
            }
        }
        return r;
    }
    let (one_of, other) = (subject.again(), subject.again());
    let (a, b, c) = (numbers(all), numbers(all), numbers(all));
    proof_decl! { let ghost (a_is, b_is, c_is) = (a@, b@, c@); }
    let first = ask(one_of, operator(size), a, Some(As::Number), false);
    let second = ask(other, operator(size), b, Some(As::Auto), false);
    let third = ask(subject, operator(size), c, None, false);
    let why = unknown("conversion");
    let ways = vec![first, second, third];
    proof_decl! { let ghost ways_are = ways@; }
    let r = Predicate::one_of(&why, ways);
    proof! {
        assert(ways_are =~= seq![first, second, third]);
        assert forall|q: Asked, w: World, at: Scope, v: Value, set: Several, ms: Seq<Modifier>|
            w.env == q.env && meaning::size_in(ms) == size && meaning::part_in(ms) == part && #[trigger] as_one(w, subject, at, v) && #[trigger] are(all@, set) implies may_be(w, r, at, only(#[trigger] meaning::measured(q, v, set, ms))) by {
            lemma_again(w, subject, one_of, at, v);
            lemma_again(w, subject, other, at, v);
            lemma_sizes(q, w, first, one_of, a_is, size, 0, at, v, all@, set);
            lemma_sizes(q, w, second, other, b_is, size, 1, at, v, all@, set);
            lemma_sizes(q, w, third, subject, c_is, size, 2, at, v, all@, set);
            let say = |how: int| tested(q, v, set, sizes(size, how));
            lemma_three(q, w, r, why, ways_are, at, say(0), say(1), say(2));
        }
    }
    r
}

verus! {

/// One of three predicates comes to what the product's answer picks.
proof fn lemma_three(q: Asked, w: World, r: Predicate, why: crate::form::Unknown, of: Seq<Predicate>, at: Scope, a: Truth, b: Truth, c: Truth)
    requires
        w.env == q.env,
        why.name() == "sigma:"@ + "conversion"@,
        of.len() == 3,
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Open(open) && open.id == why.name() && (open.candidates matches Some(ps) && each_says(of, ps))),
        may_be(w, of[0], at, only(a)),
        may_be(w, of[1], at, only(b)),
        may_be(w, of[2], at, only(c)),
    ensures
        may_be(w, r, at, only(if answer(q, "conversion"@, 3) == 0 {
            a
        } else if answer(q, "conversion"@, 3) == 1 {
            b
        } else {
            c
        })),
{
    let n = answer(q, "conversion"@, 3);
    let may = seq![only(a), only(b), only(c)];
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies comes_to(w, p, at, only(if n == 0 {
        a
    } else if n == 1 {
        b
    } else {
        c
    })) by {
        let open = p->Open_0;
        let ps = open.candidates->0;
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]) && says(of[2].formal(), ps[2]));
        lemma_open_comes(w, open, at, may);
    }
}

} // verus!
