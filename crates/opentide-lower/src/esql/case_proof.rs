//! The proof of `CASE`: its cases are chosen as `meaning` chooses them, the
//! first whose condition is true, and what it gives is the value of that one,
//! or of the last argument alone, or null.

use opentide_esql::reading::{Call, Expr, Says};
use opentide_semantics::canonical::get;
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::condition_proof::lemma_steady;
use super::expr::{Lower, Stands};
use super::expr_proof::lemma_steady_under;
use super::fits::{
    agrees_case_types, agrees_chain, agrees_chain_types, agrees_range, calls, cols_of, covered,
    everywhere, fits, gives_call, gives_expr, said_of, shaped, steady, truth_of, typed,
    whole_literal, with_type, worth_of, written_only,
};
use super::meaning::{self, Asked};
use super::value::{Ty, Val};
use super::widened::{scalar_number, widened_of};
use crate::form::{Predicate, Term, Value as _};
use crate::made::{cases_say, plainly, says_term};
use crate::told::exact::{may_be, only};
use crate::told::filled::{elsewhere, stays_truth, stays_worth};
use crate::told::outcomes::drafts::{
    lemma_choose_worth_any, lemma_wider_worth_any, lemma_worth_just,
};
use crate::told::outcomes::{Comes, chooses, chosen, just, worth_any};
use crate::told::worth;
use opentide_semantics::env::Fate;

verus! {

// What Elasticsearch takes ----------------------------------------------------------
/// Whether the argument at `i` of a `CASE` of `n` is one of its values: the
/// second, the fourth and so on, and the last. The others are its conditions.
pub(super) open spec fn is_value_at(i: int, n: int) -> bool {
    i % 2 == 1 || i == n - 1
}

/// The types of the arguments of a `CASE`, null where an argument is a
/// condition.
pub(super) open spec fn vals(cols: meaning::Columns, args: Seq<Expr>) -> Seq<Ty> {
    Seq::new(
        args.len(),
        |i: int|
            if is_value_at(i, args.len() as int) {
                meaning::type_of(cols, args[i])
            } else {
                Ty::Null
            },
    )
}

/// The first of some types that is not null, or null where there is none.
pub(super) open spec fn first_known(types: Seq<Ty>) -> Ty
    decreases types.len(),
{
    if types.len() == 0 {
        Ty::Null
    } else {
        let before = first_known(types.drop_last());
        if before is Null {
            types.last()
        } else {
            before
        }
    }
}

/// Whether Elasticsearch accepts a value of type `t` beside a first value that
/// is not null and has type `first`: another of the same type, as long as the
/// mapping says it (`Unknown` is no type to compare); or a number of a narrower
/// type, which it casts to the first (`ImplicitCasting` of `Analyzer.java`:
/// `integer` to `long`, and both to `double`). `keyword` and `text` are one
/// type to it, as to [`Ty`]. [`Ty`] joins `long` and `unsigned_long`, so this
/// takes a few that Elasticsearch refuses, which leaves nothing accepted out.
pub(super) open spec fn fits_into(first: Ty, t: Ty) -> bool {
    t is Null || (t == first && !(first is Unknown)) || (first is Long && t is Int) || (
    first is Double && (t is Int || t is Long))
}

/// The values of a `CASE` are those that Elasticsearch accepts after the first
/// that is not null ([`fits_into`]).
#[verifier::opaque]
pub(super) open spec fn agreed(cols: meaning::Columns, args: Seq<Expr>) -> bool {
    forall|i: int|
        0 <= i < args.len() ==> fits_into(
            first_known(vals(cols, args)),
            #[trigger] vals(cols, args)[i],
        )
}

/// What Elasticsearch takes of a `CASE` that the lowering reads as `meaning`
/// does: two arguments or more, none of them `*` or a map of options, and
/// values that it accepts beside the first ([`agreed`]).
pub(super) open spec fn agrees_case(cols: meaning::Columns, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (c.name@ == "case"@ ==> {
        &&& c.args@.len() > 1
        &&& forall|i: int| 0 <= i < c.args@.len() ==> !written_only(#[trigger] c.args@[i])
        &&& agreed(cols, c.args@)
    })
}

/// A `CASE` that gives `double` takes the values that are numbers, or none, and
/// no list: the lowering reads a list too (`widened`), which the proof does not.
/// Measured on 9.5.6: `CASE(c, 1.5, [1, 2])` is `[1.5, [1.0, 2.0]]`.
pub(super) open spec fn agrees_case_values(q: Asked, of: Expr) -> bool {
    of.says matches Says::Call(c) ==> (c.name@ == "case"@ && meaning::type_of(q.cols, of) is Double
        ==> forall|i: int|
        0 <= i < c.args@.len() && is_value_at(i, c.args@.len() as int) ==> scalar_number(
            meaning::value(q, #[trigger] c.args@[i]),
        ))
}

/// A first known type does not change where null follows.
pub(super) proof fn lemma_first_known_push(types: Seq<Ty>, x: Ty)
    ensures
        first_known(types.push(x)) == if first_known(types) is Null {
            x
        } else {
            first_known(types)
        },
{
    assert(types.push(x).drop_last() =~= types);
    assert(types.push(x).last() == x);
}

/// The first known type is the first of those that are not null.
proof fn lemma_first_known_filter(types: Seq<Ty>, p: spec_fn(Ty) -> bool)
    requires
        forall|t: Ty| #[trigger] p(t) == !(t is Null),
    ensures
        types.filter(p).len() > 0 ==> types.filter(p)[0] == first_known(types),
        types.filter(p).len() > 0 ==> !(first_known(types) is Null),
        types.filter(p).len() == 0 ==> first_known(types) is Null,
    decreases types.len(),
{
    if types.len() > 0 {
        let before = types.drop_last();
        lemma_first_known_filter(before, p);
        reveal_with_fuel(Seq::<Ty>::filter, 2);
        assert(types =~= before.push(types.last()));
        lemma_first_known_push(before, types.last());
        let kept = before.filter(p);
        if kept.len() > 0 {
            assert(types.filter(p)[0] == kept[0]);
        } else if p(types.last()) {
            assert(types.filter(p) =~= seq![types.last()]);
        }
    } else {
        reveal_with_fuel(Seq::<Ty>::filter, 1);
    }
}

/// A first known type that is not null stays as more types follow.
proof fn lemma_first_known_stable(types: Seq<Ty>, k: int, m: int)
    requires
        0 <= k <= m <= types.len(),
        !(first_known(types.take(k)) is Null),
    ensures
        first_known(types.take(m)) == first_known(types.take(k)),
    decreases m - k,
{
    if m > k {
        lemma_first_known_stable(types, k, m - 1);
        assert(types.take(m) =~= types.take(m - 1).push(types[m - 1]));
        lemma_first_known_push(types.take(m - 1), types[m - 1]);
    }
}

/// The type of a `CASE` is the first of its values that is not null.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_case_type(cols: meaning::Columns, of: Expr, c: Call)
    requires
        of.says == Says::Call(c),
        c.name@ == "case"@,
    ensures
        meaning::type_of(cols, of) == first_known(vals(cols, c.args@)),
{
    let n = c.args@.len();
    meaning::lemma_types_to(cols, of, n);
    let types = meaning::types_to(cols, of, n);
    let values = Seq::new(
        types.len(),
        |i: int|
            if i % 2 == 1 || i == types.len() - 1 {
                types[i]
            } else {
                Ty::Null
            },
    );
    assert(values =~= vals(cols, c.args@)) by {
        assert forall|i: int| 0 <= i < n implies values[i] == vals(cols, c.args@)[i] by {
            assert(types[i] == meaning::type_at(cols, of, i));
        }
    }
    let p = |t: Ty| !(t is Null);
    lemma_first_known_filter(values, p);
    assert(meaning::type_of(cols, of) == meaning::call_of(c.name@, types));
}

// What is built -------------------------------------------------------------------------
/// What a condition among the values stands as: nothing right under a `NOT`.
pub(super) open spec fn cleared(stands: Stands) -> Stands {
    Stands { choosing: stands.choosing, several: stands.several, under_not: false }
}

/// What the lowering has made of the first cases of a `CASE`: for each, the
/// predicate says its condition, and the value is worth what its argument is.
#[verifier::opaque]
pub(super) open spec fn built(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
) -> bool {
    &&& cases.len() == thens.len()
    &&& 2 * cases.len() <= args.len()
    &&& forall|k: int|
        0 <= k < cases.len() ==> {
            &&& truth_of(l, (#[trigger] cases[k]).0, args[2 * k], cleared(stands))
            &&& gives_expr(l, thens[k], args[2 * k + 1], stands)
            &&& cases[k].1 == thens[k].term
        }
}

/// Nothing is built of a `CASE` at first.
pub(super) proof fn lemma_built_start(l: Lower<'_>, args: Seq<Expr>, stands: Stands)
    ensures
        built(l, args, stands, Seq::empty(), Seq::empty()),
{
    reveal(built);
}

/// What `built` says of one case.
pub(super) proof fn lemma_built_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    k: int,
)
    requires
        built(l, args, stands, cases, thens),
        0 <= k < cases.len(),
    ensures
        truth_of(l, cases[k].0, args[2 * k], cleared(stands)),
        gives_expr(l, thens[k], args[2 * k + 1], stands),
        cases[k].1 == thens[k].term,
{
    reveal(built);
}

/// Whether the arguments of a `CASE` are such that what the lowering knows of
/// their values is read as `meaning` does: none beside aggregates, `*` or a
/// map, and each typed.
pub(super) open spec fn lined(l: Lower<'_>, args: Seq<Expr>) -> bool {
    &&& l.aggs is None
    &&& forall|i: int|
        0 <= i < args.len() ==> !written_only(#[trigger] args[i]) && typed(cols_of(l.env), args[i])
}

/// What a step of the type of a `CASE` keeps: a value after the first `i`
/// arguments, `i` being even, that stands second.
pub(super) proof fn lemma_type_step(
    cols: meaning::Columns,
    args: Seq<Expr>,
    i: int,
    from: Ty,
    next: Ty,
    to: Ty,
)
    requires
        0 <= i,
        i + 1 < args.len(),
        i % 2 == 0,
        agreed(cols, args),
        from == first_known(vals(cols, args).take(i)),
        from is Null || from == first_known(vals(cols, args)),
        next == vals(cols, args)[i + 1],
        from is Null ==> to == next,
        next is Null ==> to == from,
        from == next ==> to == from,
        !(from is Null) && !(next is Null) ==> to == from || to == with_type(from, next),
    ensures
        to == first_known(vals(cols, args).take(i + 2)),
        to is Null || to == first_known(vals(cols, args)),
{
    let v = vals(cols, args);
    let n = args.len() as int;
    assert(!is_value_at(i, n));
    assert(v[i] is Null);
    assert(v.take(i + 2) =~= v.take(i).push(v[i]).push(v[i + 1]));
    lemma_first_known_push(v.take(i), v[i]);
    lemma_first_known_push(v.take(i).push(v[i]), v[i + 1]);
    reveal(agreed);
    assert(fits_into(first_known(v), v[i + 1]));
    if !(to is Null) {
        lemma_first_known_stable(v, i + 2, n);
        assert(v.take(n) =~= v);
    }
}

/// The same for the last argument, which a `CASE` of an odd number of arguments
/// has for its `else`.
pub(super) proof fn lemma_type_last(
    cols: meaning::Columns,
    args: Seq<Expr>,
    from: Ty,
    next: Ty,
    to: Ty,
)
    requires
        args.len() % 2 == 1,
        agreed(cols, args),
        from == first_known(vals(cols, args).take(args.len() - 1)),
        from is Null || from == first_known(vals(cols, args)),
        next == vals(cols, args)[args.len() - 1],
        from is Null ==> to == next,
        next is Null ==> to == from,
        from == next ==> to == from,
        !(from is Null) && !(next is Null) ==> to == from || to == with_type(from, next),
    ensures
        to == first_known(vals(cols, args)),
{
    let v = vals(cols, args);
    let n = args.len() as int;
    assert(v.take(n) =~= v);
    assert(v.take(n) =~= v.take(n - 1).push(v[n - 1]));
    lemma_first_known_push(v.take(n - 1), v[n - 1]);
    reveal(agreed);
    assert(fits_into(first_known(v), v[n - 1]));
}

/// The type of what is built at the end of a `CASE` of an even number of
/// arguments is the first known of its values.
pub(super) proof fn lemma_type_even(cols: meaning::Columns, args: Seq<Expr>, from: Ty)
    requires
        args.len() % 2 == 0,
        from == first_known(vals(cols, args).take(args.len() as int)),
    ensures
        from == first_known(vals(cols, args)),
{
    assert(vals(cols, args).take(args.len() as int) =~= vals(cols, args));
}

/// A case more: its condition and its value.
pub(super) proof fn lemma_case_pushed(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    when: Predicate,
    then: Val,
    ty: Ty,
    next: Ty,
    i: int,
)
    requires
        i == 2 * cases.len(),
        i + 1 < args.len(),
        thens.len() == cases.len(),
        built(l, args, stands, cases, thens),
        truth_of(l, when, args[i], cleared(stands)),
        gives_expr(l, then, args[i + 1], stands),
        lined(l, args) && agreed(cols_of(l.env), args) ==> {
            &&& ty == first_known(vals(cols_of(l.env), args).take(i))
            &&& (ty is Null || ty == first_known(vals(cols_of(l.env), args)))
        },
        ty is Null ==> next == then.ty,
        then.ty is Null ==> next == ty,
        ty == then.ty ==> next == ty,
        !(ty is Null) && !(then.ty is Null) ==> next == ty || next == with_type(ty, then.ty),
    ensures
        built(l, args, stands, cases.push((when, then.term)), thens.push(then)),
        lined(l, args) && agreed(cols_of(l.env), args) ==> {
            &&& next == first_known(vals(cols_of(l.env), args).take(i + 2))
            &&& (next is Null || next == first_known(vals(cols_of(l.env), args)))
        },
{
    lemma_pushed_built(l, args, stands, cases, thens, when, then, i);
    if lined(l, args) && agreed(cols_of(l.env), args) {
        lemma_pushed_type(l, args, stands, then, ty, next, i);
    }
}

/// What is built after a case more.
#[verifier::spinoff_prover]
proof fn lemma_pushed_built(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    when: Predicate,
    then: Val,
    i: int,
)
    requires
        i == 2 * cases.len(),
        i + 1 < args.len(),
        thens.len() == cases.len(),
        built(l, args, stands, cases, thens),
        truth_of(l, when, args[i], cleared(stands)),
        gives_expr(l, then, args[i + 1], stands),
    ensures
        built(l, args, stands, cases.push((when, then.term)), thens.push(then)),
{
    reveal(built);
    let more = cases.push((when, then.term));
    let thens_more = thens.push(then);
    assert forall|k: int| 0 <= k < more.len() implies {
        &&& truth_of(l, (#[trigger] more[k]).0, args[2 * k], cleared(stands))
        &&& gives_expr(l, thens_more[k], args[2 * k + 1], stands)
        &&& more[k].1 == thens_more[k].term
    } by {
        if k < cases.len() {
            assert(more[k] == cases[k]);
            assert(thens_more[k] == thens[k]);
        } else {
            assert(k == i / 2);
        }
    }
}

/// The type after a case more.
#[verifier::spinoff_prover]
proof fn lemma_pushed_type(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    then: Val,
    ty: Ty,
    next: Ty,
    i: int,
)
    requires
        0 <= i,
        i % 2 == 0,
        i + 1 < args.len(),
        gives_expr(l, then, args[i + 1], stands),
        lined(l, args),
        agreed(cols_of(l.env), args),
        ty == first_known(vals(cols_of(l.env), args).take(i)),
        ty is Null || ty == first_known(vals(cols_of(l.env), args)),
        ty is Null ==> next == then.ty,
        then.ty is Null ==> next == ty,
        ty == then.ty ==> next == ty,
        !(ty is Null) && !(then.ty is Null) ==> next == ty || next == with_type(ty, then.ty),
    ensures
        next == first_known(vals(cols_of(l.env), args).take(i + 2)),
        next is Null || next == first_known(vals(cols_of(l.env), args)),
{
    let cols = cols_of(l.env);
    assert(typed(cols, args[i + 1]));
    assert(shaped(cols, then, args[i + 1]));
    assert(then.ty == vals(cols, args)[i + 1]) by {
        assert(is_value_at(i + 1, args.len() as int));
    }
    lemma_type_step(cols, args, i, ty, then.ty, next);
}

/// The last argument, which a `CASE` of an odd number of arguments has for its
/// `else`.
pub(super) proof fn lemma_case_ends(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    rest: Val,
    ty: Ty,
    next: Ty,
    i: int,
)
    requires
        i == 2 * cases.len(),
        0 <= i < args.len(),
        i + 1 >= args.len(),
        gives_expr(l, rest, args[i], stands),
        lined(l, args) && agreed(cols_of(l.env), args) ==> {
            &&& ty == first_known(vals(cols_of(l.env), args).take(i))
            &&& (ty is Null || ty == first_known(vals(cols_of(l.env), args)))
        },
        ty is Null ==> next == rest.ty,
        rest.ty is Null ==> next == ty,
        ty == rest.ty ==> next == ty,
        !(ty is Null) && !(rest.ty is Null) ==> next == ty || next == with_type(ty, rest.ty),
    ensures
        args.len() % 2 == 1,
        i == args.len() - 1,
        cases.len() == args.len() / 2,
        lined(l, args) && agreed(cols_of(l.env), args) ==> next == first_known(
            vals(cols_of(l.env), args),
        ),
{
    if lined(l, args) && agreed(cols_of(l.env), args) {
        let cols = cols_of(l.env);
        assert(typed(cols, args[i]));
        assert(shaped(cols, rest, args[i]));
        assert(is_value_at(i, args.len() as int));
        lemma_type_last(cols, args, ty, rest.ty, next);
    }
}

/// A `CASE` of an even number of arguments has no `else`.
pub(super) proof fn lemma_case_even(
    l: Lower<'_>,
    args: Seq<Expr>,
    ty: Ty,
    cases: Seq<(Predicate, Term)>,
    i: int,
)
    requires
        i == 2 * cases.len(),
        i >= args.len(),
        i <= args.len(),
        lined(l, args) && agreed(cols_of(l.env), args) ==> {
            &&& ty == first_known(vals(cols_of(l.env), args).take(i))
            &&& (ty is Null || ty == first_known(vals(cols_of(l.env), args)))
        },
    ensures
        args.len() % 2 == 0,
        cases.len() == args.len() / 2,
        lined(l, args) && agreed(cols_of(l.env), args) ==> ty == first_known(
            vals(cols_of(l.env), args),
        ),
{
    if lined(l, args) && agreed(cols_of(l.env), args) {
        lemma_type_even(cols_of(l.env), args, ty);
    }
}

// What is widened ------------------------------------------------------------------------
/// Whether the cases made of `base`, each term widened where `wide`, are those
/// that `made` has: the same conditions.
#[verifier::opaque]
pub(super) open spec fn widened_cases(
    base: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    wide: bool,
) -> bool {
    &&& base.len() == made.len()
    &&& forall|k: int|
        0 <= k < base.len() ==> {
            &&& (#[trigger] made[k]).0 == base[k].0
            &&& wide ==> widened_of(base[k].1, made[k].1)
            &&& !wide ==> made[k].1 == base[k].1
        }
}

/// What `widened_cases` says of one case.
pub(super) proof fn lemma_widened_at(
    base: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    wide: bool,
    k: int,
)
    requires
        widened_cases(base, made, wide),
        0 <= k < base.len(),
    ensures
        made[k].0 == base[k].0,
        wide ==> widened_of(base[k].1, made[k].1),
        !wide ==> made[k].1 == base[k].1,
{
    reveal(widened_cases);
}

/// Cases that are not widened are the cases.
pub(super) proof fn lemma_widened_same(base: Seq<(Predicate, Term)>)
    ensures
        widened_cases(base, base, false),
{
    reveal(widened_cases);
}

/// What a value is in the type of a `CASE` is no list where it is none.
proof fn lemma_case_value_not_list(t: Ty, v: Value)
    requires
        !(v is List),
    ensures
        !(meaning::case_value(t, v) is List),
{
}

/// A value of a `CASE` that stays as the term of its argument, or is that term
/// widened, is worth what it is in the type of the `CASE`.
proof fn lemma_branch_worth(
    w: World,
    at: Scope,
    base: Term,
    made: Term,
    wide: bool,
    ty: Ty,
    v: Value,
)
    requires
        wide == (ty is Double),
        stays_worth(w, base, at, v),
        wide ==> widened_of(base, made) && scalar_number(v),
        !wide ==> made == base,
    ensures
        stays_worth(w, made, at, meaning::case_value(ty, v)),
{
    if wide {
        assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
            w,
            made,
            here,
            meaning::case_value(ty, v),
        ) by {
            assert(worth(w, base, here, v));
        }
    }
}

// What is chosen -------------------------------------------------------------------------
/// The cases from `k` on, by what their conditions and values are for a
/// question, choose what `meaning` gives from the argument at `2 k`.
#[verifier::spinoff_prover]
proof fn lemma_chooses(
    q: Asked,
    of: Expr,
    args: Seq<Expr>,
    may: Seq<(crate::told::exact::May, Comes)>,
    other: Option<Comes>,
    f: Fate<Value>,
    k: nat,
)
    requires
        of.says matches Says::Call(c) && c.args@ == args,
        args.len() > 1,
        may.len() == args.len() / 2,
        forall|j: int|
            0 <= j < may.len() ==> (#[trigger] may[j]).0 == only(meaning::holds(q, args[2 * j]))
                && may[j].1 == just(
                meaning::case_value(
                    meaning::type_of(q.cols, of),
                    meaning::value(q, args[2 * j + 1]),
                ),
            ),
        other == if args.len() % 2 == 1 {
            Some(
                just(
                    meaning::case_value(
                        meaning::type_of(q.cols, of),
                        meaning::value(q, args[args.len() - 1]),
                    ),
                ),
            )
        } else {
            None
        },
        k <= may.len(),
        chooses(may.skip(k as int), other, f),
    ensures
        f == Ok::<Value, opentide_semantics::env::Stop>(meaning::case_from(q, of, 2 * k)),
    decreases may.len() - k,
{
    hide(meaning::holds);
    hide(meaning::value);
    hide(meaning::type_of);
    hide(meaning::case_value);
    hide(meaning::case_from);
    meaning::lemma_case_step(q, of, args, 2 * k);
    if k == may.len() {
        assert(may.skip(k as int).len() == 0);
        if args.len() % 2 == 1 {
            meaning::lemma_case_step(q, of, args, (args.len() - 1) as nat);
        }
    } else {
        let rest = may.skip(k as int);
        assert(rest[0] == may[k as int]);
        assert(rest.drop_first() =~= may.skip(k as int + 1));
        meaning::lemma_case_step(q, of, args, 2 * k);
        let t = meaning::holds(q, args[2 * k as int]);
        if t is True {
            assert(may[k as int].0 == only(t));
        }
        if !(t is True) {
            lemma_chooses(q, of, args, may, other, f, k + 1);
        }
    }
}

/// The argument of a call is covered and steady where the call is, none is `*`
/// or a map, and the values are numbers where the call gives `double`.
#[verifier::spinoff_prover]
proof fn lemma_part(q: Asked, stands: Stands, of: Expr, c: Call, i: int)
    requires
        of.says == Says::Call(c),
        c.name@ == "case"@,
        0 <= i < c.args@.len(),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        covered(q, stands.choosing, c.args@[i]),
        steady(q, stands, c.args@[i]),
        !written_only(c.args@[i]),
        is_value_at(i, c.args@.len() as int) && meaning::type_of(q.cols, of) is Double
            ==> scalar_number(meaning::value(q, c.args@[i])),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    reveal_with_fuel(everywhere, 2);
    assert(agrees_case_types(q.cols, of));
    assert(agrees_case_values(q, of));
}

/// What a condition says in a value is what it holds.
#[verifier::spinoff_prover]
proof fn lemma_said_holds(q: Asked, stands: Stands, of: Expr)
    requires
        steady(q, stands, of),
    ensures
        said_of(q, of, cleared(stands)) == meaning::holds(q, of),
{
    reveal_with_fuel(everywhere, 1);
}

/// A condition among the values stands as it does, and says what it holds.
#[verifier::spinoff_prover]
proof fn lemma_cond_truth(
    l: Lower<'_>,
    p: Predicate,
    cond: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        truth_of(l, p, cond, cleared(stands)),
        fits(l, q, w, at),
        covered(q, stands.choosing, cond),
        steady(q, stands, cond),
        !written_only(cond),
    ensures
        stays_truth(w, p, at, meaning::holds(q, cond)),
{
    lemma_steady(q, stands, cleared(stands), cond);
    lemma_steady_under(q, cleared(stands), cond);
    lemma_said_holds(q, stands, cond);
}

/// A value among the values is worth what it is.
#[verifier::spinoff_prover]
proof fn lemma_then_worth(
    l: Lower<'_>,
    v: Val,
    e: Expr,
    stands: Stands,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        gives_expr(l, v, e, stands),
        fits(l, q, w, at),
        covered(q, stands.choosing, e),
        steady(q, stands, e),
        !written_only(e),
    ensures
        stays_worth(w, v.term, at, meaning::value(q, e)),
        v.one ==> !(meaning::value(q, e) is List),
{
    assert(worth_of(l, v, e, stands));
}

/// What one case of a `CASE` is worth in one place, for one question: its
/// condition says what it holds, and its value is what it is in the type of the
/// `CASE`.
#[verifier::spinoff_prover]
proof fn lemma_case_at(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    wide: bool,
    of: Expr,
    q: Asked,
    w: World,
    at: Scope,
    k: int,
)
    requires
        built(l, args, stands, cases, thens),
        widened_cases(cases, made, wide),
        0 <= k < cases.len(),
        cases.len() == thens.len(),
        2 * k + 1 < args.len(),
        wide == (meaning::type_of(q.cols, of) is Double),
        calls(of, "case"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_truth(w, made[k].0, at, meaning::holds(q, args[2 * k])),
        stays_worth(
            w,
            made[k].1,
            at,
            meaning::case_value(meaning::type_of(q.cols, of), meaning::value(q, args[2 * k + 1])),
        ),
        thens[k].one ==> !(meaning::value(q, args[2 * k + 1]) is List),
{
    hide(covered);
    hide(fits);
    hide(steady);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    lemma_built_at(l, args, stands, cases, thens, k);
    lemma_widened_at(cases, made, wide, k);
    lemma_part(q, stands, of, c, 2 * k);
    lemma_cond_truth(l, cases[k].0, args[2 * k], stands, q, w, at);
    lemma_part(q, stands, of, c, 2 * k + 1);
    lemma_then_worth(l, thens[k], args[2 * k + 1], stands, q, w, at);
    assert(is_value_at(2 * k + 1, args.len() as int));
    lemma_branch_worth(
        w,
        at,
        cases[k].1,
        made[k].1,
        wide,
        meaning::type_of(q.cols, of),
        meaning::value(q, args[2 * k + 1]),
    );
}

/// The same of the last argument, which is the value where no condition holds.
#[verifier::spinoff_prover]
proof fn lemma_case_else(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    v: Val,
    made: Term,
    wide: bool,
    of: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() > 1,
        gives_expr(l, v, args[args.len() - 1], stands),
        wide == (meaning::type_of(q.cols, of) is Double),
        wide ==> widened_of(v.term, made),
        !wide ==> made == v.term,
        calls(of, "case"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(
            w,
            made,
            at,
            meaning::case_value(
                meaning::type_of(q.cols, of),
                meaning::value(q, args[args.len() - 1]),
            ),
        ),
        v.one ==> !(meaning::value(q, args[args.len() - 1]) is List),
{
    hide(covered);
    hide(fits);
    hide(steady);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    lemma_part(q, stands, of, c, args.len() - 1);
    lemma_then_worth(l, v, args[args.len() - 1], stands, q, w, at);
    assert(is_value_at(args.len() - 1, args.len() as int));
    lemma_branch_worth(
        w,
        at,
        v.term,
        made,
        wide,
        meaning::type_of(q.cols, of),
        meaning::value(q, args[args.len() - 1]),
    );
}

/// What a `CASE` is worth in one place, by what its cases are worth.
#[verifier::spinoff_prover]
proof fn lemma_case_chosen(
    args: Seq<Expr>,
    made: Seq<(Predicate, Term)>,
    last: Option<Term>,
    r: Val,
    of: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() > 1,
        made.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(made, ps) && match (last, other) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        calls(of, "case"@, args),
        forall|k: int|
            0 <= k < made.len() ==> #[trigger] stays_truth(
                w,
                made[k].0,
                at,
                meaning::holds(q, args[2 * k]),
            ),
        forall|k: int|
            0 <= k < made.len() ==> #[trigger] stays_worth(
                w,
                made[k].1,
                at,
                meaning::case_value(
                    meaning::type_of(q.cols, of),
                    meaning::value(q, args[2 * k + 1]),
                ),
            ),
        last matches Some(t) ==> stays_worth(
            w,
            t,
            at,
            meaning::case_value(
                meaning::type_of(q.cols, of),
                meaning::value(q, args[args.len() - 1]),
            ),
        ),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
{
    let m = made.len();
    let n = args.len();
    let ty = meaning::type_of(q.cols, of);
    let may = Seq::new(
        m,
        |k: int|
            (
                only(meaning::holds(q, args[2 * k])),
                just(meaning::case_value(ty, meaning::value(q, args[2 * k + 1]))),
            ),
    );
    let other: Option<Comes> = if n % 2 == 1 {
        Some(just(meaning::case_value(ty, meaning::value(q, args[n - 1]))))
    } else {
        None
    };
    let picked = meaning::case_from(q, of, 0);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(
        w,
        r.term,
        here,
        picked,
    ) by {
        assert forall|k: int| 0 <= k < m implies may_be(w, (#[trigger] made[k]).0, here, may[k].0)
            && worth_any(w, made[k].1, here, may[k].1) by {
            assert(stays_truth(w, made[k].0, at, meaning::holds(q, args[2 * k])));
            assert(stays_worth(
                w,
                made[k].1,
                at,
                meaning::case_value(ty, meaning::value(q, args[2 * k + 1])),
            ));
            lemma_worth_just(
                w,
                made[k].1,
                here,
                meaning::case_value(ty, meaning::value(q, args[2 * k + 1])),
            );
        }
        if last is Some {
            assert(stays_worth(
                w,
                last->0,
                at,
                meaning::case_value(ty, meaning::value(q, args[n - 1])),
            ));
            lemma_worth_just(
                w,
                last->0,
                here,
                meaning::case_value(ty, meaning::value(q, args[n - 1])),
            );
        }
        lemma_choose_worth_any(w, r.term, made, last, here, may, other);
        assert forall|f: Fate<Value>| #[trigger] chosen(may, other)(f) implies just(picked)(f) by {
            assert(chosen(may, other)(f) == chooses(may, other, f));
            assert(may.skip(0) =~= may);
            lemma_chooses(q, of, args, may, other, f, 0);
        }
        lemma_wider_worth_any(w, r.term, here, chosen(may, other), just(picked));
        lemma_worth_just(w, r.term, here, picked);
    }
    assert(meaning::value(q, of) == picked);
}

/// What `CASE` gives from the argument at `2 k` on is no list where each value
/// is none.
#[verifier::spinoff_prover]
proof fn lemma_not_list(
    q: Asked,
    of: Expr,
    args: Seq<Expr>,
    thens: Seq<Val>,
    last: Option<Val>,
    k: nat,
)
    requires
        of.says matches Says::Call(c) && c.args@ == args,
        args.len() > 1,
        thens.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        forall|j: int|
            0 <= j < thens.len() ==> ((#[trigger] thens[j]).one ==> !(meaning::value(
                q,
                args[2 * j + 1],
            ) is List)),
        last matches Some(v) ==> (v.one ==> !(meaning::value(q, args[args.len() - 1]) is List)),
        forall|j: int| 0 <= j < thens.len() ==> (#[trigger] thens[j]).one,
        last matches Some(v) ==> v.one,
        k <= thens.len(),
    ensures
        !(meaning::case_from(q, of, 2 * k) is List),
    decreases thens.len() - k,
{
    meaning::lemma_case_step(q, of, args, 2 * k);
    if k < thens.len() {
        assert(thens[k as int].one);
        lemma_case_value_not_list(
            meaning::type_of(q.cols, of),
            meaning::value(q, args[2 * k as int + 1]),
        );
        if !(meaning::holds(q, args[2 * k as int]) is True) {
            lemma_not_list(q, of, args, thens, last, k + 1);
        }
    } else if args.len() % 2 == 1 {
        lemma_case_value_not_list(
            meaning::type_of(q.cols, of),
            meaning::value(q, args[args.len() - 1]),
        );
    }
}

/// What the arguments and the question say of a `CASE` that is covered.
#[verifier::spinoff_prover]
proof fn lemma_lined(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    of: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        calls(of, "case"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        lined(l, args),
        agreed(cols_of(l.env), args),
        q.cols == cols_of(l.env),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    assert forall|i: int| 0 <= i < args.len() implies !written_only(#[trigger] args[i]) && typed(
        cols_of(l.env),
        args[i],
    ) by {
        lemma_part(q, stands, of, c, i);
    }
    reveal_with_fuel(everywhere, 1);
    assert(agrees_case_types(q.cols, of));
}

/// What a `CASE` is worth, for one question.
#[verifier::spinoff_prover]
proof fn lemma_case_question(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    last: Option<Val>,
    last_made: Option<Term>,
    wide: bool,
    r: Val,
    of: Expr,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        args.len() > 1,
        built(l, args, stands, cases, thens),
        widened_cases(cases, made, wide),
        cases.len() == thens.len(),
        cases.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        (last is Some) == (last_made is Some),
        last matches Some(v) ==> gives_expr(l, v, args[args.len() - 1], stands),
        last matches Some(v) ==> (wide ==> widened_of(v.term, last_made->0)) && (!wide
            ==> last_made->0 == v.term),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(made, ps) && match (last_made, other) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        lined(l, args) && agreed(cols_of(l.env), args) ==> r.ty == first_known(
            vals(cols_of(l.env), args),
        ),
        wide == (r.ty is Double),
        r.one ==> (forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one) && (
        last matches Some(v) ==> v.one),
        calls(of, "case"@, args),
        fits(l, q, w, at),
        covered(q, stands.choosing, of),
        steady(q, stands, of),
    ensures
        stays_worth(w, r.term, at, meaning::value(q, of)),
        r.one ==> !(meaning::value(q, of) is List),
{
    hide(covered);
    hide(fits);
    hide(steady);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    lemma_lined(l, args, stands, of, q, w, at);
    lemma_case_type(q.cols, of, c);
    assert(wide == (meaning::type_of(q.cols, of) is Double));
    let m = cases.len();
    let n = args.len();
    assert forall|k: int| 0 <= k < m implies #[trigger] stays_truth(
        w,
        made[k].0,
        at,
        meaning::holds(q, args[2 * k]),
    ) by {
        lemma_case_at(l, args, stands, cases, made, thens, wide, of, q, w, at, k);
    }
    assert forall|k: int| 0 <= k < m implies #[trigger] stays_worth(
        w,
        made[k].1,
        at,
        meaning::case_value(meaning::type_of(q.cols, of), meaning::value(q, args[2 * k + 1])),
    ) by {
        lemma_case_at(l, args, stands, cases, made, thens, wide, of, q, w, at, k);
    }
    if last is Some {
        lemma_case_else(l, args, stands, last->0, last_made->0, wide, of, q, w, at);
    }
    lemma_widened_len(cases, made, wide);
    lemma_case_chosen(args, made, last_made, r, of, q, w, at);
    if r.one {
        assert forall|j: int| 0 <= j < thens.len() implies ((#[trigger] thens[j]).one ==> !(
        meaning::value(q, args[2 * j + 1]) is List)) by {
            lemma_case_at(l, args, stands, cases, made, thens, wide, of, q, w, at, j);
        }
        lemma_not_list(q, of, args, thens, last, 0);
    }
}

/// The cases that are made are as many as those they are made of.
proof fn lemma_widened_len(base: Seq<(Predicate, Term)>, made: Seq<(Predicate, Term)>, wide: bool)
    requires
        widened_cases(base, made, wide),
    ensures
        base.len() == made.len(),
{
    reveal(widened_cases);
}

// What `CASE` gives ------------------------------------------------------------------------
/// What the lowering knows of a `CASE`'s value beside its term, as far as
/// `meaning` asks what the query writes.
#[verifier::spinoff_prover]
proof fn lemma_case_shape(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    thens: Seq<Val>,
    last: Option<Val>,
    r: Val,
    of: Expr,
)
    requires
        args.len() > 1,
        thens.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        forall|k: int|
            0 <= k < thens.len() ==> gives_expr(l, #[trigger] thens[k], args[2 * k + 1], stands),
        last matches Some(v) ==> gives_expr(l, v, args[args.len() - 1], stands),
        calls(of, "case"@, args),
        lined(l, args),
        agreed(cols_of(l.env), args),
        r.ty == first_known(vals(cols_of(l.env), args)),
        r.one ==> (forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one) && (
        last matches Some(v) ==> v.one),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
    ensures
        shaped(cols_of(l.env), r, of),
{
    let cols = cols_of(l.env);
    let c = match of.says {
        Says::Call(c) => c,
        _ => arbitrary(),
    };
    lemma_case_type(cols, of, c);
    assert(r.ty == meaning::type_of(cols, of));
    if r.one {
        meaning::lemma_singles_to(cols, of, args.len());
        assert forall|i: int| 0 <= i < args.len() implies #[trigger] meaning::single_at(
            cols,
            of,
            i,
        ) by {
            if i % 2 == 1 {
                let k = (i - 1) / 2;
                assert(i == 2 * k + 1);
                assert(thens[k].one);
                assert(shaped(cols, thens[k], args[i]));
            } else if i == args.len() - 1 {
                assert(last is Some);
                assert(shaped(cols, last->0, args[i]));
            }
        }
        assert(meaning::call_single(c.name@, meaning::singles_to(cols, of, args.len()), r.ty));
    }
    assert(meaning::text_literal(of) is None);
    assert(whole_literal(of) is None);
}

/// A `CASE` is shaped as `meaning` says, where it is typed.
#[verifier::spinoff_prover]
proof fn lemma_case_given(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    thens: Seq<Val>,
    last: Option<Val>,
    r: Val,
    of: Expr,
)
    requires
        args.len() > 1,
        thens.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        forall|k: int|
            0 <= k < thens.len() ==> gives_expr(l, #[trigger] thens[k], args[2 * k + 1], stands),
        last matches Some(v) ==> gives_expr(l, v, args[args.len() - 1], stands),
        calls(of, "case"@, args),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        lined(l, args) && agreed(cols_of(l.env), args) ==> r.ty == first_known(
            vals(cols_of(l.env), args),
        ),
        r.one ==> (forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one) && (
        last matches Some(v) ==> v.one),
    ensures
        l.aggs is None && !written_only(of) && typed(cols_of(l.env), of) ==> shaped(
            cols_of(l.env),
            r,
            of,
        ),
{
    hide(agrees_chain_types);
    hide(agrees_chain);
    hide(agrees_range);
    let cols = cols_of(l.env);
    if l.aggs is None && !written_only(of) && typed(cols, of) {
        reveal_with_fuel(everywhere, 2);
        assert(agrees_case_types(cols, of));
        assert forall|i: int| 0 <= i < args.len() implies !written_only(#[trigger] args[i])
            && typed(cols, args[i]) by {}
        assert(lined(l, args));
        lemma_case_shape(l, args, stands, thens, last, r, of);
    }
}

/// A `CASE` is worth what `meaning` gives, for every question.
#[verifier::spinoff_prover]
proof fn lemma_case_worthy(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    last: Option<Val>,
    last_made: Option<Term>,
    wide: bool,
    r: Val,
    of: Expr,
)
    requires
        args.len() > 1,
        built(l, args, stands, cases, thens),
        widened_cases(cases, made, wide),
        cases.len() == thens.len(),
        cases.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        (last is Some) == (last_made is Some),
        last matches Some(v) ==> gives_expr(l, v, args[args.len() - 1], stands),
        last matches Some(v) ==> (wide ==> widened_of(v.term, last_made->0)) && (!wide
            ==> last_made->0 == v.term),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(made, ps) && match (last_made, other) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        lined(l, args) && agreed(cols_of(l.env), args) ==> r.ty == first_known(
            vals(cols_of(l.env), args),
        ),
        wide == (r.ty is Double),
        r.one ==> (forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one) && (
        last matches Some(v) ==> v.one),
        calls(of, "case"@, args),
    ensures
        worth_of(l, r, of, stands),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger stays_worth(w, r.term, at, meaning::value(q, of))]
        fits(l, q, w, at) && covered(q, stands.choosing, of) && steady(q, stands, of) implies {
        &&& stays_worth(w, r.term, at, meaning::value(q, of))
        &&& r.one ==> !(meaning::value(q, of) is List)
    } by {
        lemma_case_question(
            l,
            args,
            stands,
            cases,
            made,
            thens,
            last,
            last_made,
            wide,
            r,
            of,
            q,
            w,
            at,
        );
    }
}

/// What a `CASE` of the cases built, and an `else` or none, gives. `made` are the
/// cases with each term widened where the `CASE` gives `double`.
pub(super) proof fn lemma_case(
    l: Lower<'_>,
    args: Seq<Expr>,
    stands: Stands,
    cases: Seq<(Predicate, Term)>,
    made: Seq<(Predicate, Term)>,
    thens: Seq<Val>,
    last: Option<Val>,
    last_made: Option<Term>,
    wide: bool,
    r: Val,
)
    requires
        args.len() > 1,
        built(l, args, stands, cases, thens),
        widened_cases(cases, made, wide),
        cases.len() == thens.len(),
        cases.len() == args.len() / 2,
        (args.len() % 2 == 1) == (last is Some),
        (last is Some) == (last_made is Some),
        last matches Some(v) ==> gives_expr(l, v, args[args.len() - 1], stands),
        last matches Some(v) ==> (wide ==> widened_of(v.term, last_made->0)) && (!wide
            ==> last_made->0 == v.term),
        forall|x: means::Term| #[trigger]
            says_term(r.term.formal(), x) ==> (x matches means::Term::Choose(ps, other)
                && cases_say(made, ps) && match (last_made, other) {
                (Some(t), Some(y)) => says_term(t.formal(), *y),
                (None, None) => true,
                _ => false,
            }),
        plainly(r.term.formal()),
        get(r.term.formal(), "const"@) is None,
        get(r.term.formal(), "field"@) is None,
        lined(l, args) && agreed(cols_of(l.env), args) ==> r.ty == first_known(
            vals(cols_of(l.env), args),
        ),
        wide == (r.ty is Double),
        r.one ==> (forall|k: int| 0 <= k < thens.len() ==> (#[trigger] thens[k]).one) && (
        last matches Some(v) ==> v.one),
    ensures
        gives_call(l, r, "case"@, args, stands),
{
    assert forall|of: Expr| #[trigger] calls(of, "case"@, args) implies gives_expr(
        l,
        r,
        of,
        stands,
    ) by {
        assert forall|k: int| 0 <= k < thens.len() implies gives_expr(
            l,
            #[trigger] thens[k],
            args[2 * k + 1],
            stands,
        ) by {
            lemma_built_at(l, args, stands, cases, thens, k);
        }
        lemma_case_given(l, args, stands, thens, last, r, of);
        lemma_case_worthy(l, args, stands, cases, made, thens, last, last_made, wide, r, of);
    }
}

} // verus!
