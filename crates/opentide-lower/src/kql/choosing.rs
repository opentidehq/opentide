//! The walk of the calls that ask of a value or choose one, whose arguments are values alone:
//! `isempty`, `isnull` and their opposites, `iff`, `case` and `coalesce`. The other calls are walked in `calling`.
//!
//! Verus: pending #5243
use vstd::prelude::*;

use super::Kql;
use super::calls;
#[cfg(verus_keep_ghost)]
use super::calls::{
    all_worth, arguments_taken, as_they_are, coalesce_shape, is_mixed, loose_unsettled,
};
#[cfg(verus_keep_ghost)]
use super::chosen_values::{
    asked_first, case_said, cases_worth, choice_named, choice_value, chosen_type, first_of,
    fits_case, fits_choice, fits_coalesce, is_texts, lemma_a_condition, lemma_cases_mean,
    lemma_coalesce_taken, made_choice, names_a_column, picked, said_args, said_at, said_cases,
    tests_said, texts_unsettled, types_said, values_said,
};
#[cfg(verus_keep_ghost)]
use super::frame::{
    asked, covered, goes_on, holds, is_part, lemma_ready_at, means_term, ready, values_of,
    walks_term, walks_terms, walks_test,
};
#[cfg(verus_keep_ghost)]
use super::meaning::calls::{all_values, any_type};
#[cfg(verus_keep_ghost)]
use super::meaning::values::asks;
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, loose};
#[cfg(verus_keep_ghost)]
use super::rows::no_constant;
use super::scalar::{Expressed, Row};
use super::tree::{Argument, Expr, Says};
use super::types::Type;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::plainly;
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use crate::told::exact::{May, may_be};
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::drafts::lemma_wider_worth_any;
#[cfg(verus_keep_ghost)]
use crate::told::outcomes::{Comes, chosen, worth_any};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;

/// What a call asks of its value, or how it chooses one.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy)]
pub(super) enum Choice {
    /// `isempty(x)`; `true`: that it is not.
    Empty(bool),
    /// `isnull(x)`; `true`: that it is not.
    Null(bool),
    /// `case(a, x, …, y)`, and `iff(a, x, y)`, which is one.
    Case,
    /// `coalesce(a, b, …)`.
    Coalesce,
}

/// What a name asks, of so many arguments.
#[verus_spec(r =>
    ensures
        r == choice_named(name@, count as nat),
        r matches Some(choice) ==> takes(choice, count as nat),
)]
pub(super) fn choice_of(name: &str, count: usize) -> Option<Choice> {
    if count == 0 {
        return None;
    }
    if count > 1 {
        return if (name == "iff" || name == "iif") && count == 3
            || name == "case" && count > 2 && count % 2 == 1
        {
            Some(Choice::Case)
        } else if name == "coalesce" {
            Some(Choice::Coalesce)
        } else {
            None
        };
    }
    if name == "isempty" {
        Some(Choice::Empty(false))
    } else if name == "isnotempty" || name == "notempty" {
        Some(Choice::Empty(true))
    } else if name == "isnull" {
        Some(Choice::Null(false))
    } else if name == "isnotnull" || name == "notnull" {
        Some(Choice::Null(true))
    } else {
        None
    }
}

/// Whether an expression names a column of a row.
#[verus_spec(r =>
    ensures
        forall|q: Asked| #[trigger] q.columns == super::frame::known(row.columns@) ==> r == names_a_column(q, *of),
)]
fn is_a_column(of: &Expr, row: &Row<'_>) -> bool {
    match &of.says {
        Says::Name(name) => row.find(name.text.as_str()).is_some(),
        _ => false,
    }
}

/// Some terms and their types, each apart.
#[verus_spec(r =>
    ensures
        r.0@.len() == r.1@.len() == all@.len(),
        forall|i: int| 0 <= i < all@.len() ==> (#[trigger] all@[i]) == (r.0@[i], r.1@[i]),
)]
fn parted(all: Vec<(Term, Type)>) -> (Vec<Term>, Vec<Type>) {
    let mut terms: Vec<Term> = Vec::with_capacity(all.len());
    let mut types: Vec<Type> = Vec::with_capacity(all.len());
    proof_decl! { let ghost whole = all@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == whole,
            terms@.len() == types@.len() == iter.index(),
            forall|i: int| 0 <= i < terms@.len() ==> (#[trigger] whole[i]) == (terms@[i], types@[i]),
    ))]
    for (term, ty) in all {
        proof! { assert((term, ty) == whole[iter.index() as int]); }
        terms.push(term);
        types.push(ty);
    }
    (terms, types)
}

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::unbound;
verus! {

/// Whether what is asked is asked of so many values.
pub(in crate::kql) open spec fn takes(choice: Choice, n: nat) -> bool {
    match choice {
        Choice::Empty(_) | Choice::Null(_) => n == 1,
        Choice::Case => n >= 3 && n % 2 == 1,
        Choice::Coalesce => n >= 2,
    }
}

/// The numbers of a condition and its value.
pub(in crate::kql) open spec fn is_pair(q: Asked, of: Seq<Expr>, i: int) -> bool {
    holds(q, of[2 * i]) && covered(q, of[2 * i + 1])
}

/// Whether a case is what a condition and its value mean.
pub(in crate::kql) open spec fn means_case(
    one: (Predicate, Term),
    ty: Type,
    q: Asked,
    w: World,
    at: Scope,
    when: Expr,
    then: Expr,
) -> bool {
    &&& may_be(w, one.0, at, meaning::test(q, when))
    &&& means_term((one.1, ty), q, w, at, then)
}

/// What the walk of the first conditions and their values promises.
pub(in crate::kql) open spec fn walks_cases(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    r: Seq<(Predicate, Term)>,
    types: Seq<Type>,
) -> bool {
    &&& r.len() == types.len()
    &&& 2 * r.len() <= of.len()
    &&& forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < r.len() ==> #[trigger] is_pair(q, of, i)) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> forall|i: int|
                0 <= i < r.len() ==> means_case(
                    #[trigger] r[i],
                    types[i],
                    q,
                    w,
                    at,
                    of[2 * i],
                    of[2 * i + 1],
                )
        }
}

/// The conditions and values so far, and one more.
proof fn lemma_one_more_case(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    k3: Kql,
    row3: Row,
    of: Seq<Expr>,
    made: Seq<(Predicate, Term)>,
    types: Seq<Type>,
    when: Predicate,
    then: (Term, Type),
)
    requires
        walks_cases(k, row0, k1, row1, of, made, types),
        2 * made.len() + 1 < of.len(),
        walks_test(k1, row1, k2, row2, of[2 * made.len() as int], when),
        walks_term(k2, row2, k3, row3, of[2 * made.len() as int + 1], then),
    ensures
        walks_cases(k, row0, k3, row3, of, made.push((when, then.0)), types.push(then.1)),
{
    let (all, kinds, n) = (made.push((when, then.0)), types.push(then.1), made.len() as int);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < all.len() ==> #[trigger] is_pair(q, of, i)) implies goes_with(
        unbound(q),
        k,
        k3,
    ) && row3 == row0 && (ready(q, w, k, k3) ==> forall|i: int|
        0 <= i < all.len() ==> means_case(
            #[trigger] all[i],
            kinds[i],
            q,
            w,
            at,
            of[2 * i],
            of[2 * i + 1],
        )) by {
        assert(is_pair(q, of, n));
        assert(goes_with(unbound(q), k, k1) && row1 == row0);
        assert(asked(k1, row1, q));
        assert(goes_with(unbound(q), k1, k2) && row2 == row1);
        assert(asked(k2, row2, q));
        assert(goes_with(unbound(q), k2, k3) && row3 == row2);
        if ready(q, w, k, k3) {
            lemma_ready_at(q, w, k, k1, k3);
            lemma_ready_at(q, w, k1, k2, k3);
            assert forall|i: int| 0 <= i < all.len() implies means_case(
                #[trigger] all[i],
                kinds[i],
                q,
                w,
                at,
                of[2 * i],
                of[2 * i + 1],
            ) by {
                if i < n {
                    assert(all[i] == made[i] && kinds[i] == types[i]);
                }
            }
        }
    }
}

/// Each condition of a `case` that the proof covers is a test, and its value a value.
proof fn lemma_pairs(q: Asked, of: Seq<Expr>)
    requires
        fits_case(q, of),
        forall|i: int| 0 <= i < of.len() ==> covered(q, #[trigger] of[i]),
    ensures
        forall|i: int| 0 <= i && 2 * i + 1 < of.len() ==> #[trigger] is_pair(q, of, i),
{
    assert forall|i: int| 0 <= i && 2 * i + 1 < of.len() implies #[trigger] is_pair(q, of, i) by {
        lemma_a_condition(q, of, i);
        let (when, then) = (of[2 * i], of[2 * i + 1]);
        assert(covered(q, when) && covered(q, then));
        assert(holds(q, when));
    }
}

/// What the cases and the last value make is what the `case` means.
proof fn lemma_case_made(
    k: Kql,
    row0: Row,
    k1: Kql,
    row1: Row,
    k2: Kql,
    row2: Row,
    of: Seq<Expr>,
    made: Seq<(Predicate, Term)>,
    types: Seq<Type>,
    last: (Term, Type),
    r: (Term, Type),
)
    requires
        walks_cases(k, row0, k1, row1, of, made, types),
        of.len() == 2 * made.len() + 1,
        of.len() >= 3,
        walks_term(k1, row1, k2, row2, of.last(), last),
        no_constant(r.0.formal()),
        r.1 == chosen_type(types.push(last.1)),
        forall|q: Asked, w: World, at: Scope, whens: Seq<May>, vals: Seq<Comes>|
            #![trigger asks(q, w, at), cases_worth(w, at, made, last.0, whens, vals)]
            q.rows == k2.s.follows().says().rows && asks(q, w, at) && cases_worth(
                w,
                at,
                made,
                last.0,
                whens,
                vals,
            ) && (is_texts(types.push(last.1)) ==> texts_unsettled(
                made,
                last.0,
                types.push(last.1),
            )) ==> worth_any(
                w,
                r.0,
                at,
                chosen(
                    said_cases(q, whens, vals, types.push(last.1)),
                    Some(said_at(q, vals, types.push(last.1), whens.len() as int)),
                ),
            ),
    ensures
        walks_choice(k, row0, k2, row2, Choice::Case, of, Expressed::Value(r.0, r.1)),
{
    let choice = Choice::Case;
    let n = made.len() as int;
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) && fits_choice(
            q,
            choice,
            of,
        ) implies goes_with(unbound(q), k, k2) && row2 == row0 && (ready(q, w, k, k2)
        ==> made_choice(Expressed::Value(r.0, r.1), q, w, at, choice, of)) by {
        lemma_pairs(q, of);
        assert(asked(k1, row1, q));
        assert(covered(q, of.last()));
        if ready(q, w, k, k2) {
            lemma_ready_at(q, w, k, k1, k2);
            lemma_case_worth(q, w, at, of, made, types, last, r);
        }
    }
}

/// The same of one row.
proof fn lemma_case_worth(
    q: Asked,
    w: World,
    at: Scope,
    of: Seq<Expr>,
    made: Seq<(Predicate, Term)>,
    types: Seq<Type>,
    last: (Term, Type),
    r: (Term, Type),
)
    requires
        asks(q, w, at),
        fits_case(q, of),
        of.len() == 2 * made.len() + 1,
        types.len() == made.len(),
        forall|i: int|
            0 <= i < made.len() ==> means_case(
                #[trigger] made[i],
                types[i],
                q,
                w,
                at,
                of[2 * i],
                of[2 * i + 1],
            ),
        means_term(last, q, w, at, of.last()),
        no_constant(r.0.formal()),
        r.1 == chosen_type(types.push(last.1)),
        forall|whens: Seq<May>, vals: Seq<Comes>| #[trigger]
            cases_worth(w, at, made, last.0, whens, vals) && (is_texts(types.push(last.1))
                ==> texts_unsettled(made, last.0, types.push(last.1))) ==> worth_any(
                w,
                r.0,
                at,
                chosen(
                    said_cases(q, whens, vals, types.push(last.1)),
                    Some(said_at(q, vals, types.push(last.1), whens.len() as int)),
                ),
            ),
    ensures
        made_choice(Expressed::Value(r.0, r.1), q, w, at, Choice::Case, of),
{
    let (whens, vals) = (tests_said(q, asked_first(of)), values_said(q, picked(of)));
    let (all, n) = (types.push(last.1), made.len() as int);
    assert(all =~= types_said(q, picked(of))) by {
        assert forall|i: int| 0 <= i < all.len() implies #[trigger] all[i] == types_said(
            q,
            picked(of),
        )[i] by {
            if i < n {
                assert(means_case(made[i], types[i], q, w, at, of[2 * i], of[2 * i + 1]));
            }
        }
    }
    assert(cases_worth(w, at, made, last.0, whens, vals)) by {
        assert forall|i: int| 0 <= i < n implies may_be(w, (#[trigger] made[i]).0, at, whens[i])
            && worth_any(w, made[i].1, at, vals[i]) by {
            assert(means_case(made[i], types[i], q, w, at, of[2 * i], of[2 * i + 1]));
        }
    }
    if is_texts(all) {
        assert forall|i: int| 0 <= i < n && all[i] == Type::Dyn implies super::own::constant_in(
            (#[trigger] made[i]).1,
        ) is None by {
            assert(means_case(made[i], types[i], q, w, at, of[2 * i], of[2 * i + 1]));
            assert(loose(meaning::type_of(q, picked(of)[i])));
        }
        if all[n] == Type::Dyn {
            assert(loose(meaning::type_of(q, picked(of)[n])));
        }
    }
    lemma_cases_mean(q, of);
    let said = said_cases(q, whens, vals, all);
    let end = said_at(q, vals, all, whens.len() as int);
    assert(whens.len() == n);
    assert(worth_any(w, r.0, at, chosen(said, Some(end))));
    assert(case_said(q, of) == chosen(said, Some(end)));
    lemma_wider_worth_any(w, r.0, at, case_said(q, of), choice_value(q, Choice::Case, of));
}

/// The values of a `coalesce` make what it means.
proof fn lemma_coalesce_made(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Seq<Expr>,
    made: Seq<(Term, Type)>,
    terms: Seq<Term>,
    types: Seq<Type>,
    r: (Term, Type),
)
    requires
        of.len() >= 2,
        walks_terms(k, row0, after, row1, of, made),
        terms.len() == types.len() == made.len(),
        forall|i: int| 0 <= i < made.len() ==> (#[trigger] made[i]) == (terms[i], types[i]),
        no_constant(r.0.formal()),
        r.1 == any_type(types),
        coalesces(after.s.follows().says().rows, terms, types, r),
    ensures
        walks_choice(k, row0, after, row1, Choice::Coalesce, of, Expressed::Value(r.0, r.1)),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row0, q), asks(q, w, at)]
        asked(k, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) && fits_choice(
            q,
            Choice::Coalesce,
            of,
        ) implies goes_with(unbound(q), k, after) && row1 == row0 && (ready(q, w, k, after)
        ==> made_choice(Expressed::Value(r.0, r.1), q, w, at, Choice::Coalesce, of)) by {
        if ready(q, w, k, after) {
            assert forall|i: int| 0 <= i < of.len() implies means_term(
                (#[trigger] terms[i], types[i]),
                q,
                w,
                at,
                of[i],
            ) by {
                assert(made[i] == (terms[i], types[i]));
            }
            lemma_coalesce_worth(q, w, at, of, terms, types, r);
        }
    }
}

/// What [`calls::coalesced`] says of what it made.
spec fn coalesces(rows: RowsSay, terms: Seq<Term>, types: Seq<Type>, r: (Term, Type)) -> bool {
    &&& is_mixed(types, r.1) ==> forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, terms, at, may)]
        q.rows == rows && asks(q, w, at) && all_worth(w, terms, at, may) && (r.1 == Type::Str
            ==> loose_unsettled(terms, types)) ==> worth_any(
            w,
            r.0,
            at,
            first_of(said_args(q, may, types, r.1)),
        )
    &&& forall|q: Asked, w: World, at: Scope, may: Seq<Comes>|
        #![trigger asks(q, w, at), all_worth(w, terms, at, may)]
        asks(q, w, at) && all_worth(w, terms, at, may) && as_they_are(q, may, types, r.1)
            && coalesce_shape(types, r.1, may) ==> worth_any(
            w,
            r.0,
            at,
            first_of(arguments_taken(q, may, types, r.1)),
        )
}

/// The same of one row.
proof fn lemma_coalesce_worth(
    q: Asked,
    w: World,
    at: Scope,
    of: Seq<Expr>,
    terms: Seq<Term>,
    types: Seq<Type>,
    r: (Term, Type),
)
    requires
        asks(q, w, at),
        fits_coalesce(q, of),
        terms.len() == types.len() == of.len(),
        forall|i: int|
            0 <= i < of.len() ==> means_term((#[trigger] terms[i], types[i]), q, w, at, of[i]),
        no_constant(r.0.formal()),
        r.1 == any_type(types),
        coalesces(q.rows, terms, types, r),
    ensures
        made_choice(Expressed::Value(r.0, r.1), q, w, at, Choice::Coalesce, of),
{
    let args = values_said(q, of);
    assert(types =~= types_said(q, of)) by {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] types[i] == types_said(
            q,
            of,
        )[i] by {
            assert(means_term((terms[i], types[i]), q, w, at, of[i]));
        }
    }
    assert(all_worth(w, terms, at, args)) by {
        assert forall|i: int| 0 <= i < terms.len() implies worth_any(
            w,
            #[trigger] terms[i],
            at,
            args[i],
        ) by {
            assert(means_term((terms[i], types[i]), q, w, at, of[i]));
        }
    }
    lemma_coalesce_taken(q, of);
    if is_mixed(types, r.1) {
        if r.1 == Type::Str {
            assert forall|i: int|
                0 <= i < terms.len() && loose(types[i]) implies super::own::constant_in(
                #[trigger] terms[i],
            ) is None by {
                assert(means_term((terms[i], types[i]), q, w, at, of[i]));
                assert(loose(meaning::type_of(q, of[i])));
            }
        }
        lemma_wider_worth_any(
            w,
            r.0,
            at,
            first_of(said_args(q, args, types, r.1)),
            choice_value(q, Choice::Coalesce, of),
        );
    } else {
        assert(coalesce_shape(types, r.1, args));
    }
}

/// What the walk of such a call promises: what [`super::frame::walks`] does, of the values
/// that it is given.
pub(in crate::kql) open spec fn walks_choice(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    choice: Choice,
    of: Seq<Expr>,
    r: Expressed,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row0, q), asks(q, w, at)]
        asked(before, row0, q) && asks(q, w, at) && (forall|i: int|
            0 <= i < of.len() ==> covered(q, #[trigger] of[i])) && fits_choice(q, choice, of) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& row1 == row0
            &&& ready(q, w, before, after) ==> made_choice(r, q, w, at, choice, of)
        }
}

} // verus!

#[verus_verify]
impl Kql<'_> {
    /// A call that asks of its value, or chooses one.
    #[verus_spec(r =>
        requires
            all_values(args@),
            takes(choice, args@.len()),
        ensures
            is_part(r),
            walks_choice(*old(self), *old(row), *final(self), *final(row), choice, values_of(args@), r),
        decreases args@, 2nat,
    )]
    pub(super) fn choose(
        &mut self,
        choice: Choice,
        args: &[Argument],
        row: &mut Row<'_>,
    ) -> Expressed {
        match choice {
            Choice::Case => {
                let (term, ty) = self.cases(args, row);
                return Expressed::Value(term, ty);
            }
            Choice::Coalesce => {
                let (term, ty) = self.first_present(args, row);
                return Expressed::Value(term, ty);
            }
            Choice::Empty(_) | Choice::Null(_) => {}
        }
        proof! { assert(args@[0] is Of); }
        let Argument::Of(of) = &args[0] else {
            // Every argument is a value.
            return Expressed::Test(Predicate::truth(Term::constant(Constant::Missing)));
        };
        proof! { assert(values_of(args@) =~= seq![*of]); }
        Expressed::Test(self.asked_of(choice, of, row))
    }

    /// `case(a, x, b, y, z)`, and `iff(a, x, y)`.
    #[verus_spec(r =>
        requires
            all_values(args@),
            args@.len() >= 3,
            args@.len() % 2 == 1,
        ensures
            plainly(r.0.formal()),
            walks_choice(*old(self), *old(row), *final(self), *final(row), Choice::Case, values_of(args@), Expressed::Value(r.0, r.1)),
        decreases args@, 0nat,
    )]
    fn cases(&mut self, args: &[Argument], row: &mut Row<'_>) -> (Term, Type) {
        proof_decl! { let ghost (k, row0, parts) = (*self, *row, values_of(args@)); }
        let mut cases: Vec<(Predicate, Term)> = Vec::new();
        let mut types: Vec<Type> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                all_values(args@),
                parts == values_of(args@),
                args@.len() % 2 == 1,
                i == 2 * cases@.len(),
                i < args@.len(),
                forall|j: int| 0 <= j < cases@.len() ==> plainly((#[trigger] cases@[j]).1.formal()),
                walks_cases(k, row0, *self, *row, parts, cases@, types@),
            decreases args@.len() - i,
        ))]
        while args.len() - i > 1 {
            proof_decl! { let ghost (k1, row1, made, kinds) = (*self, *row, cases@, types@); }
            proof! { assert(args@[i as int] is Of && args@[i + 1] is Of); }
            let when = match &args[i] {
                Argument::Of(of) => self.test(of, row),
                // Every argument is a value.
                _ => return (Term::constant(Constant::Missing), Type::Unknown),
            };
            proof_decl! { let ghost (k2, row2) = (*self, *row); }
            let (then, ty) = match &args[i + 1] {
                Argument::Of(of) => self.stored(of, row, true),
                _ => return (Term::constant(Constant::Missing), Type::Unknown),
            };
            cases.push((when, then));
            types.push(ty);
            proof! {
                lemma_one_more_case(k, row0, k1, row1, k2, row2, *self, *row, parts, made, kinds, when, (then, ty));
            }
            i += 2;
        }
        proof_decl! { let ghost (k1, row1, made, kinds) = (*self, *row, cases@, types@); }
        proof! { assert(args@[i as int] is Of); }
        let (last, ty) = match &args[i] {
            Argument::Of(of) => self.stored(of, row, true),
            _ => return (Term::constant(Constant::Missing), Type::Unknown),
        };
        types.push(ty);
        let r = calls::chosen(self.s.followed(), cases, last, &types);
        proof! {
            assert(parts.last() == parts[i as int]);
            lemma_case_made(k, row0, k1, row1, *self, *row, parts, made, kinds, (last, ty), r);
        }
        r
    }

    /// `coalesce(a, b)`.
    #[verus_spec(r =>
        requires
            all_values(args@),
            args@.len() >= 2,
        ensures
            plainly(r.0.formal()),
            walks_choice(*old(self), *old(row), *final(self), *final(row), Choice::Coalesce, values_of(args@), Expressed::Value(r.0, r.1)),
        decreases args@, 1nat,
    )]
    fn first_present(&mut self, args: &[Argument], row: &mut Row<'_>) -> (Term, Type) {
        proof_decl! { let ghost (k, row0) = (*self, *row); }
        let all = self.arguments("coalesce", args, row);
        proof_decl! { let ghost made = all@; }
        let (terms, types) = parted(all);
        proof_decl! { let ghost was = terms@; }
        proof! {
            assert forall|i: int| 0 <= i < was.len() implies plainly((#[trigger] was[i]).formal()) by {
                assert(made[i] == (was[i], types@[i]));
            }
        }
        match calls::coalesced(self.s.followed(), terms, &types) {
            Some(r) => {
                proof! {
                    lemma_coalesce_made(k, row0, *self, *row, values_of(args@), made, was, types@, r);
                }
                r
            }
            // There is one of two values or more.
            None => (Term::constant(Constant::Missing), Type::Unknown),
        }
    }

    /// What `isempty` and `isnull` ask of a value.
    #[verus_spec(r =>
        ensures
            choice is Empty || choice is Null ==> walks_choice(*old(self), *old(row), *final(self), *final(row), choice, seq![*of], Expressed::Test(r)),
        decreases *of, 5nat,
    )]
    fn asked_of(&mut self, choice: Choice, of: &Expr, row: &mut Row<'_>) -> Predicate {
        // A `dynamic` list of one empty text is no empty text, and so is a list of a null.
        let (term, ty) = if matches!(choice, Choice::Null(_)) || row.find_dyn(of) {
            self.stored(of, row, false)
        } else {
            self.term(of, row)
        };
        let profile = self.s.followed();
        match choice {
            Choice::Empty(negated) => calls::is_empty(profile, term, ty, negated),
            // A string that is a column is not read: it never is null.
            Choice::Null(negated) if matches!(ty, Type::Str) && is_a_column(of, row) => {
                calls::never_null(profile, negated)
            }
            Choice::Null(negated) => calls::is_null(profile, term, ty, negated),
            Choice::Case | Choice::Coalesce => Predicate::truth(term),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Choice, choice_of, parted};
    use crate::form::{Predicate, Term};
    use crate::kql::types::Type;
    use crate::kql::{calls, profile};

    #[test]
    fn a_name_chooses_by_how_many_values_it_has() {
        for (name, counts) in [
            ("iff", &[3][..]),
            ("iif", &[3]),
            ("case", &[3, 5, 7]),
            ("coalesce", &[2, 3, 4, 5, 6, 7]),
            ("isempty", &[1]),
            ("strlen", &[]),
        ] {
            for count in 0..8 {
                let is_one = choice_of(name, count).is_some();
                assert_eq!(is_one, counts.contains(&count), "{name} of {count}");
            }
        }
        for (name, negated) in [("isempty", false), ("isnotempty", true), ("notempty", true)] {
            assert!(matches!(choice_of(name, 1), Some(Choice::Empty(of)) if of == negated));
        }
        for (name, negated) in [("isnull", false), ("isnotnull", true), ("notnull", true)] {
            assert!(matches!(choice_of(name, 1), Some(Choice::Null(of)) if of == negated));
        }
    }

    #[test]
    fn terms_and_types_are_parted_in_their_order() {
        let (terms, types) = parted(vec![
            (Term::text("a"), Type::Str),
            (Term::field("n", None), Type::Long),
        ]);
        assert!(format!("{:?}", terms[1].draft()).contains("field"));
        assert!(matches!(types[..], [Type::Str, Type::Long]));
    }

    #[test]
    fn a_dynamic_beside_a_string_is_its_text() {
        let profile = profile().unwrap();
        let chosen = |other: Type, types: &[Type]| {
            let cases = vec![(
                Predicate::truth(Term::field("b", None)),
                Term::field("s", None),
            )];
            let last = Term::field("d", None);
            let (term, ty) = calls::chosen(profile, cases, last, types);
            assert!(ty.is(other));
            format!("{:?}", term.draft())
        };
        let text = chosen(Type::Str, &[Type::Str, Type::Dyn]);
        let same = chosen(Type::Dyn, &[Type::Dyn, Type::Dyn]);
        assert!(text.len() > same.len());
    }
}
