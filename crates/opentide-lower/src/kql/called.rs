//! A call of a function that the query defines (#5243): its parameters are given the values of
//! the call's arguments, and its body is asked of them outside every row.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope};
use opentide_semantics::meaning::World;
use opentide_semantics::truth::Truth;
use vstd::prelude::*;

use super::frame::{
    Named, asked, covered, covers_own, declares_tables, entered, extends, given_holds,
    given_values, goes_on, had_room, has_default, holds_value, inside, is_a_value, is_apart,
    is_converted, is_nothing, is_part, is_then, keeps_hand, known, last_held, lemma_fewer_plans,
    lemma_given_later, lemma_held_later, lemma_ready_at, means, moment, reads_no_row, ready, takes,
    test_may, walks, walks_let, walks_term,
};
use super::meaning::tables::unbound;
use super::meaning::values::asks;
use super::meaning::{
    self, Asked, Bound, bound_call, constant, found, outside, own_function, positional, type_of,
};
use super::scalar::{Expressed, Row};
use super::sourced::{at_hand, hand};
use super::staged::all_apart;
use super::tree::{Argument, Body, Call, Expr, Function, Parameter, Says, Stands};
use super::types::Type;
use super::{Held, Kql};
use crate::esql::value::doubled;
use crate::form::{Predicate, Term, Value as _};
use crate::told::exact::may_be;
use crate::told::outcomes::drafts::lemma_wider_may_be;
use crate::told::outcomes::{as_value, told_value};

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
#[cfg(verus_keep_ghost)]
use super::frame::hand_goes;
verus! {

/// The value that the body of a call's function is.
spec fn body_value(c: Call) -> Expr {
    match own_function(c) {
        Some(f) => match f.body {
            Body::Value(v) => v,
            _ => arbitrary(),
        },
        None => arbitrary(),
    }
}

/// The smaller of two numbers.
pub(in crate::kql) open spec fn least(a: nat, b: nat) -> nat {
    if a < b {
        a
    } else {
        b
    }
}

/// Some things from the last to the first.
pub(in crate::kql) open spec fn reversed<T>(of: Seq<T>) -> Seq<T> {
    Seq::new(of.len(), |i: int| of[of.len() - 1 - i])
}

/// Whether each argument of a call is a value without a name.
pub(in crate::kql) open spec fn all_plain(args: Seq<Argument>) -> bool {
    forall|i: int| 0 <= i < args.len() ==> #[trigger] args[i] is Of
}

/// Whether an argument is this value, named or not.
pub(in crate::kql) open spec fn has_value(of: Argument, value: Expr) -> bool {
    match of {
        Argument::Of(v) => v == value,
        Argument::Named(_, Some(v), _) => v == value,
        _ => false,
    }
}

/// Whether a value is one of a call's, or the default.
pub(in crate::kql) open spec fn is_given_by(
    args: Seq<Argument>,
    default: Option<Expr>,
    value: Expr,
) -> bool {
    default == Some(value) || exists|j: int|
        0 <= j < args.len() && has_value(#[trigger] args[j], value)
}

/// What each parameter is given, by its number.
pub(in crate::kql) open spec fn pairs_of(given: Seq<(usize, Held, Option<&Expr>)>) -> Seq<
    (usize, Held),
> {
    given.map_values(|one: (usize, Held, Option<&Expr>)| (one.0, one.1))
}

/// The part of [`covered`] that says which calls of a function fit: [`takes`] of each argument,
/// and [`has_default`] of each parameter past them.
pub(in crate::kql) open spec fn fits_call(q: Asked, c: Call) -> bool {
    own_function(c) matches Some(f) && {
        &&& c.args@.len() <= f.takes@.len()
        &&& !declares_tables(f.lets@)
        &&& is_apart(f)
        &&& forall|i: int|
            0 <= i < c.args@.len() ==> (#[trigger] c.args@[i] matches Argument::Of(a) && covered(
                q,
                a,
            ) && takes(f.takes@[i], type_of(q, a)))
        &&& forall|i: int|
            c.args@.len() <= i < f.takes@.len() ==> has_default(#[trigger] f.takes@[i])
    }
}

/// Whether the lowering goes on, whatever it holds.
pub(in crate::kql) open spec fn on_by_same(before: Kql, after: Kql) -> bool {
    &&& after.s.follows() == before.s.follows()
    &&& after.s.named() == before.s.named()
    &&& after.s.large() == before.s.large()
    &&& after.work == before.work
    &&& after.names == before.names
    &&& after.told == before.told
    &&& after.ordered == before.ordered
    &&& after.catalog == before.catalog
    &&& after.made == before.made
}

/// The value that a parameter of a call has.
pub(in crate::kql) open spec fn parameter_of(q: Asked, c: Call, i: int) -> Bound {
    bound_call(q, c, (i + 1) as nat, 0)[own_function(c)->0.takes@[i].number as nat]
}

/// Whether the first parameters of a call are each given what the query means by its argument.
pub(in crate::kql) open spec fn each_given(
    q: Asked,
    c: Call,
    given: Seq<(usize, Held)>,
    named: Named,
) -> bool {
    forall|i: int|
        #![trigger given[i]]
        0 <= i < given.len() ==> given[i].0 == own_function(c)->0.takes@[i].number && holds_value(
            given[i].1,
            parameter_of(q, c, i),
            moment(q, named),
        )
}

/// Whether each is given by its parameter's number.
pub(in crate::kql) open spec fn each_numbered(c: Call, given: Seq<(usize, Held)>) -> bool {
    forall|i: int|
        #![trigger given[i]]
        0 <= i < given.len() ==> given[i].0 == own_function(c)->0.takes@[i].number
}

/// Whether each parameter is given a value.
pub(in crate::kql) open spec fn all_values_held(given: Seq<(usize, Held)>) -> bool {
    forall|i: int| 0 <= i < given.len() ==> (#[trigger] given[i]).1 is Value
}

/// What reading the first arguments of a call promises.
pub(in crate::kql) open spec fn binds(
    before: Kql,
    row: Row,
    after: Kql,
    c: Call,
    given: Seq<(usize, Held)>,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row, q), asks(q, w, at)]
        asked(before, row, q) && asks(q, w, at) && fits_call(q, c) ==> {
            &&& goes_with(unbound(q), before, after)
            &&& all_values_held(given)
            &&& ready(q, w, before, after) ==> each_given(q, c, given, after.s.named())
        }
}

/// Whether no call that is covered is refused.
pub(in crate::kql) open spec fn never_fits(before: Kql, row: Row, c: Call) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row, q), asks(q, w, at)]
        !(asked(before, row, q) && asks(q, w, at) && fits_call(q, c))
}

/// What is so once a function is entered: each parameter has its value.
pub(in crate::kql) open spec fn enters(
    before: Kql,
    row: Row,
    after: Kql,
    c: Call,
    fits: bool,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row, q), asks(q, w, at)]
        asked(before, row, q) && asks(q, w, at) && fits_call(q, c) ==> {
            &&& fits
            &&& after.s.follows() == before.s.follows()
            &&& extends(before.s.named(), after.s.named())
            &&& all_apart(before.s.named()) ==> all_apart(after.s.named())
            &&& after.s.large().len() >= before.s.large().len()
            &&& after.work >= before.work
            &&& after.names == before.names
            &&& after.told == before.told
            &&& after.ordered == before.ordered
            &&& after.catalog == before.catalog
            &&& hand_goes(unbound(q), before, after)
            &&& before.given@.len() <= after.given@.len()
            &&& after.given@.take(before.given@.len() as int) == before.given@
            &&& given_values(after.given@, bound_call(q, c, own_function(c)->0.takes@.len(), 0))
            &&& ready(q, w, before, after) ==> given_holds(
                after.given@,
                bound_call(q, c, own_function(c)->0.takes@.len(), 0),
                moment(q, after.s.named()),
            )
        }
}

/// What the walk of a call of the query's own function promises.
pub(in crate::kql) open spec fn walks_own(
    before: Kql,
    row: Row,
    after: Kql,
    c: Call,
    r: Expressed,
) -> bool {
    forall|e: Expr| e.says == Says::Call(c) ==> #[trigger] walks(before, row, after, row, e, r)
}

/// What the walk of an argument, or of a default, promises: what its parameter then has.
pub(in crate::kql) open spec fn walks_given(
    before: Kql,
    row: Row,
    after: Kql,
    of: Expr,
    to: Option<Type>,
    r: Held,
) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger asked(before, row, q), asks(q, w, at)]
        asked(before, row, q) && asks(q, w, at) && covered(q, of) && to == Some(type_of(q, of))
            ==> {
            &&& goes_with(unbound(q), before, after)
            &&& r is Value
            &&& ready(q, w, before, after) ==> holds_value(
                r,
                Bound::Value(meaning::value(q, of), type_of(q, of), constant(q, of)),
                moment(q, after.s.named()),
            )
        }
}

// ------------------------------------------------------------------ the arguments
/// A value of its parameter's type is given as it is.
pub(in crate::kql) proof fn lemma_given_value(
    k: Kql,
    row: Row,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    made: (Term, Type),
    to: Type,
    r: Held,
)
    requires
        row0.columns@ == row.columns@,
        row0.open == row.open,
        row0.side == row.side,
        row0.aggregates is None,
        row0.search is None,
        row0.stands == row.stands,
        plainly_made(made),
        walks_term(k, row0, after, row1, of, made),
        r matches Held::Value(t, ty) && ty == to && (made.1 == to ==> t == made.0),
    ensures
        forall|said: Option<Type>|
            said == Some(to) || said is None && to == made.1 ==> #[trigger] walks_given(
                k,
                row,
                after,
                of,
                said,
                r,
            ),
{
    assert forall|said: Option<Type>|
        said == Some(to) || said is None && to == made.1 implies #[trigger] walks_given(
        k,
        row,
        after,
        of,
        said,
        r,
    ) by {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row, q), asks(q, w, at)]
            asked(k, row, q) && asks(q, w, at) && covered(q, of) && said == Some(
                type_of(q, of),
            ) implies {
            &&& goes_with(unbound(q), k, after)
            &&& r is Value
            &&& ready(q, w, k, after) ==> holds_value(
                r,
                Bound::Value(meaning::value(q, of), type_of(q, of), constant(q, of)),
                moment(q, after.s.named()),
            )
        } by {
            assert(asked(k, row0, q));
            if ready(q, w, k, after) {
                let m = moment(q, after.s.named());
                assert(super::frame::means(Expressed::Value(made.0, made.1), q, w, at, of));
                assert forall|v: World, here: Scope| #[trigger]
                    is_then(m, v, here) implies crate::told::outcomes::worth_any(
                    v,
                    made.0,
                    here,
                    meaning::value(q, of),
                ) by {
                    assert(asks(q, v, here));
                    assert(ready(q, v, k, after));
                    assert(super::frame::means(Expressed::Value(made.0, made.1), q, v, here, of));
                }
            }
        }
    }
}

/// Whether what was made is written as a term is.
pub(in crate::kql) open spec fn plainly_made(made: (Term, Type)) -> bool {
    crate::made::plainly(made.0.formal())
}

/// The arguments of a call that fits are all without a name.
proof fn lemma_positional(args: Seq<Argument>, i: nat)
    requires
        all_plain(args),
        i <= args.len(),
    ensures
        positional(args, i) == args.len(),
    decreases args.len() - i,
{
    if i < args.len() {
        assert(args[i as int] is Of);
        lemma_positional(args, i + 1);
    }
}

/// What a parameter of a call that fits has: the value of its argument, or of its default.
proof fn lemma_parameter(q: Asked, c: Call, i: int, value: Expr)
    requires
        fits_call(q, c),
        0 <= i < own_function(c)->0.takes@.len(),
        if i < c.args@.len() {
            c.args@[i] == Argument::Of(value)
        } else {
            own_function(c)->0.takes@[i].default == Some(value)
        },
    ensures
        covered(q, value),
        takes(own_function(c)->0.takes@[i], type_of(q, value)),
        parameter_of(q, c, i) == Bound::Value(
            meaning::value(q, value),
            type_of(q, value),
            constant(q, value),
        ),
{
    let f = own_function(c)->0;
    let p = f.takes@[i];
    assert(all_plain(c.args@)) by {
        assert forall|j: int| 0 <= j < c.args@.len() implies #[trigger] c.args@[j] is Of by {}
    }
    lemma_positional(c.args@, 0);
    if i < c.args@.len() {
        assert(c.args@[i] is Of);
    } else {
        assert(has_default(p));
        lemma_no_name(c.args@, p.name@, 0);
        assert(meaning::value(q, value) == meaning::value(outside(q), value));
        assert(type_of(q, value) == type_of(outside(q), value));
        assert(constant(q, value) == constant(outside(q), value));
    }
}

/// None of them gives a parameter by its name.
proof fn lemma_no_name(args: Seq<Argument>, name: opentide_semantics::value::Text, i: nat)
    requires
        all_plain(args),
    ensures
        meaning::named(args, name, i) is None,
    decreases args.len() - i,
{
    if i < args.len() {
        assert(args[i as int] is Of);
        lemma_no_name(args, name, i + 1);
    }
}

/// Where no argument is left and there is no default, the call is none that is covered.
pub(in crate::kql) proof fn lemma_no_argument(k: Kql, row: Row, c: Call, i: nat)
    requires
        own_function(c) matches Some(f) && i < f.takes@.len() && (all_plain(c.args@) ==> i
            >= c.args@.len() && f.takes@[i as int].default is None),
    ensures
        never_fits(k, row, c),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        !(asked(k, row, q) && asks(q, w, at) && fits_call(q, c)) by {
        if fits_call(q, c) {
            assert(all_plain(c.args@)) by {
                assert forall|j: int|
                    0 <= j < c.args@.len() implies #[trigger] c.args@[j] is Of by {}
            }
            assert(has_default(own_function(c)->0.takes@[i as int]));
        }
    }
}

/// Nor is a call of a function that takes a table.
pub(in crate::kql) proof fn lemma_a_table_parameter(k: Kql, row: Row, c: Call, i: nat)
    requires
        own_function(c) matches Some(f) && i < f.takes@.len() && f.takes@[i as int].is_table,
    ensures
        never_fits(k, row, c),
{
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        !(asked(k, row, q) && asks(q, w, at) && fits_call(q, c)) by {
        if fits_call(q, c) {
            let p = own_function(c)->0.takes@[i as int];
            if i < c.args@.len() {
                assert(c.args@[i as int] is Of);
            } else {
                assert(has_default(p));
            }
        }
    }
}

/// One more parameter has its value.
pub(in crate::kql) proof fn lemma_one_more_argument(
    k: Kql,
    row: Row,
    before: Kql,
    after: Kql,
    c: Call,
    was: Seq<(usize, Held)>,
    value: Expr,
    held: Held,
)
    requires
        own_function(c) matches Some(f) && was.len() < f.takes@.len() && {
            let p = f.takes@[was.len() as int];
            &&& all_plain(c.args@) ==> if was.len() < c.args@.len() {
                c.args@[was.len() as int] == Argument::Of(value)
            } else {
                p.default == Some(value)
            }
            &&& !p.is_table ==> walks_given(before, row, after, value, p.ty, held)
        },
        binds(k, row, before, c, was),
    ensures
        binds(
            k,
            row,
            after,
            c,
            was.push((own_function(c)->0.takes@[was.len() as int].number, held)),
        ),
{
    let i = was.len() as int;
    let p = own_function(c)->0.takes@[i];
    let is = was.push((p.number, held));
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && fits_call(q, c) implies goes_with(
        unbound(q),
        k,
        after,
    ) && all_values_held(is) && (ready(q, w, k, after) ==> each_given(
        q,
        c,
        is,
        after.s.named(),
    )) by {
        assert(all_plain(c.args@)) by {
            assert forall|j: int| 0 <= j < c.args@.len() implies #[trigger] c.args@[j] is Of by {}
        }
        lemma_parameter(q, c, i, value);
        assert(asked(before, row, q));
        if ready(q, w, k, after) {
            lemma_ready_at(q, w, k, before, after);
            assert(each_given(q, c, was, before.s.named()));
            assert forall|j: int| 0 <= j < is.len() implies #[trigger] is[j].0 == own_function(
                c,
            )->0.takes@[j].number && holds_value(
                is[j].1,
                parameter_of(q, c, j),
                moment(q, after.s.named()),
            ) by {
                if j < i {
                    assert(is[j] == was[j]);
                    lemma_held_later(
                        was[j].1,
                        parameter_of(q, c, j),
                        q,
                        before.s.named(),
                        after.s.named(),
                    );
                }
            }
        }
    }
}

/// What was given last is what its number stands for.
proof fn lemma_one_more_held(
    given: Seq<(usize, Held)>,
    of: Map<nat, Bound>,
    m: super::frame::Moment,
    number: usize,
    held: Held,
    to: Bound,
)
    requires
        given_holds(given, of, m),
        holds_value(held, to, m),
    ensures
        given_holds(given.push((number, held)), of.insert(number as nat, to), m),
{
    reveal(given_holds);
    let is = given.push((number, held));
    assert(is.drop_last() =~= given);
    assert forall|n: nat| #[trigger]
        of.insert(number as nat, to).dom().contains(n) && of.insert(
            number as nat,
            to,
        )[n] is Value implies last_held(is, n) is Some && holds_value(
        last_held(is, n)->0,
        of.insert(number as nat, to)[n],
        m,
    ) by {
        if n != number as nat {
            assert(of.dom().contains(n));
        }
    }
}

/// Once the arguments are given, each parameter has its value.
proof fn lemma_all_held(
    q: Asked,
    c: Call,
    before: Seq<(usize, Held)>,
    given: Seq<(usize, Held)>,
    n: nat,
    named: Named,
)
    requires
        fits_call(q, c),
        given.len() == own_function(c)->0.takes@.len(),
        n <= given.len(),
        each_given(q, c, given, named),
        given_holds(before, q.given, moment(q, named)),
    ensures
        given_holds(before + given.take(n as int), bound_call(q, c, n, 0), moment(q, named)),
    decreases n,
{
    if n == 0 {
        assert(before + given.take(0) =~= before);
    } else {
        let i = n - 1;
        lemma_all_held(q, c, before, given, i as nat, named);
        assert(before + given.take(n as int) =~= (before + given.take(i)).push(given[i]));
        let to = parameter_of(q, c, i);
        assert(bound_call(q, c, n, 0) == bound_call(q, c, i as nat, 0).insert(
            own_function(c)->0.takes@[i].number as nat,
            to,
        ));
        lemma_one_more_held(
            before + given.take(i),
            bound_call(q, c, i as nat, 0),
            moment(q, named),
            given[i].0,
            given[i].1,
            to,
        );
    }
}

/// Once the arguments are given, each parameter has some value.
proof fn lemma_all_valued(
    q: Asked,
    c: Call,
    before: Seq<(usize, Held)>,
    given: Seq<(usize, Held)>,
    n: nat,
)
    requires
        own_function(c) is Some,
        given.len() == own_function(c)->0.takes@.len(),
        n <= given.len(),
        each_numbered(c, given),
        all_values_held(given),
        given_values(before, q.given),
    ensures
        given_values(before + given.take(n as int), bound_call(q, c, n, 0)),
    decreases n,
{
    if n == 0 {
        assert(before + given.take(0) =~= before);
    } else {
        let i = n - 1;
        lemma_all_valued(q, c, before, given, i as nat);
        let was = before + given.take(i);
        let is = before + given.take(n as int);
        assert(is =~= was.push(given[i]));
        assert(is.drop_last() =~= was);
        reveal(given_values);
        let (of, to) = (bound_call(q, c, i as nat, 0), bound_call(q, c, n, 0));
        assert forall|m: nat| #[trigger] to.dom().contains(m) && to[m] is Value implies is_a_value(
            last_held(is, m),
        ) by {
            if m != given[i].0 as nat {
                assert(of.dom().contains(m) && of[m] == to[m]);
            }
        }
    }
}

/// A function is entered with the value of each parameter.
pub(in crate::kql) proof fn lemma_enters(
    k: Kql,
    row: Row,
    read: Kql,
    after: Kql,
    c: Call,
    given: Seq<(usize, Held, Option<&Expr>)>,
)
    requires
        own_function(c) matches Some(f) && given.len() == f.takes@.len(),
        binds(k, row, read, c, pairs_of(given)),
        each_numbered(c, pairs_of(given)),
        after.s.follows() == read.s.follows(),
        after.s.named() == read.s.named(),
        after.s.large() == read.s.large(),
        after.work >= read.work,
        after.names == read.names,
        after.told == read.told,
        after.ordered == read.ordered,
        after.catalog == read.catalog,
        declares_tables(own_function(c)->0.lets@) || after.made == read.made,
        after.given@ == read.given@ + pairs_of(given),
    ensures
        enters(k, row, after, c, true),
{
    let all = pairs_of(given);
    assert forall|q: Asked, w: World, at: Scope|
        #![trigger asked(k, row, q), asks(q, w, at)]
        asked(k, row, q) && asks(q, w, at) && fits_call(q, c) implies hand_goes(
        unbound(q),
        k,
        after,
    ) && after.given@.take(k.given@.len() as int) == k.given@ && goes_with(unbound(q), k, read)
        && given_values(after.given@, bound_call(q, c, own_function(c)->0.takes@.len(), 0)) && (
    ready(q, w, k, after) ==> given_holds(
        after.given@,
        bound_call(q, c, own_function(c)->0.takes@.len(), 0),
        moment(q, after.s.named()),
    )) by {
        assert(goes_with(unbound(q), k, read));
        if !declares_tables(own_function(c)->0.lets@) {
            assert(hand(after) == hand(read));
        }
        assert((k.given@ + all).take(k.given@.len() as int) =~= k.given@);
        assert(each_numbered(c, all));
        lemma_all_valued(q, c, k.given@, all, all.len());
        assert(all.take(all.len() as int) =~= all);
        if ready(q, w, k, after) {
            assert(ready(q, w, k, read));
            lemma_given_later(k.given@, q.given, q, k.s.named(), read.s.named());
            lemma_all_held(q, c, k.given@, all, all.len(), read.s.named());
        }
    }
}

// ------------------------------------------------------------------ the call
/// A call of a function is what its body means with the arguments for its parameters.
pub(in crate::kql) proof fn lemma_called(
    k: Kql,
    row: Row,
    inside: Kql,
    done: Kql,
    after: Kql,
    c: Call,
    fits: bool,
    r: Expressed,
)
    requires
        own_function(c) is Some,
        enters(k, row, inside, c, fits),
        fits ==> (own_function(c)->0.body matches Body::Value(v) ==> walks_let(inside, done, v, r)),
        after == (Kql { given: after.given, ..done }),
        k.given@.len() <= done.given@.len() ==> after.given@ == done.given@.take(
            k.given@.len() as int,
        ),
    ensures
        walks_own(k, row, after, c, r),
{
    assert forall|e: Expr| e.says == Says::Call(c) implies #[trigger] walks(
        k,
        row,
        after,
        row,
        e,
        r,
    ) by {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row, q), asks(q, w, at)]
            asked(k, row, q) && asks(q, w, at) && covered(q, e) implies goes_with(
            unbound(q),
            k,
            after,
        ) && (ready(q, w, k, after) ==> means(r, q, w, at, e)) by {
            lemma_a_covered_call(q, e, c);
            lemma_entry(k, row, inside, c, fits, q, w, at);
            lemma_called_here(k, inside, done, after, c, r, q, w, at, e);
        }
    }
}

/// What entering a covered call gives, at one asking of it.
proof fn lemma_entry(
    k: Kql,
    row: Row,
    inside: Kql,
    c: Call,
    fits: bool,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        enters(k, row, inside, c, fits),
        asked(k, row, q),
        asks(q, w, at),
        fits_call(q, c),
    ensures
        fits,
        inside.s.follows() == k.s.follows(),
        extends(k.s.named(), inside.s.named()),
        all_apart(k.s.named()) ==> all_apart(inside.s.named()),
        inside.s.large().len() >= k.s.large().len(),
        inside.work >= k.work,
        inside.names == k.names,
        inside.told == k.told,
        inside.ordered == k.ordered,
        inside.catalog == k.catalog,
        hand_goes(unbound(q), k, inside),
        k.given@.len() <= inside.given@.len(),
        inside.given@.take(k.given@.len() as int) == k.given@,
        ready(q, w, k, inside) ==> given_holds(
            inside.given@,
            bound_call(q, c, own_function(c)->0.takes@.len(), 0),
            moment(q, inside.s.named()),
        ),
{
}

/// A covered call at one asking of it, with what entering it gave.
proof fn lemma_called_here(
    k: Kql,
    inside: Kql,
    done: Kql,
    after: Kql,
    c: Call,
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
    e: Expr,
)
    requires
        e.says == Says::Call(c),
        own_function(c) is Some,
        own_function(c)->0.body matches Body::Value(v) && walks_let(inside, done, v, r) && {
            let there = entered(q, e);
            &&& covered(there, v)
            &&& meaning::value(q, e) == meaning::value(there, v)
            &&& type_of(q, e) == type_of(there, v)
            &&& constant(there, v) is None
        },
        entered(q, e).given == bound_call(q, c, own_function(c)->0.takes@.len(), 0),
        q.rows == k.s.follows().says().rows,
        given_values(inside.given@, entered(q, e).given),
        at_hand(hand(k), unbound(q)),
        asks(q, w, at),
        inside.s.follows() == k.s.follows(),
        extends(k.s.named(), inside.s.named()),
        all_apart(k.s.named()) ==> all_apart(inside.s.named()),
        inside.s.large().len() >= k.s.large().len(),
        inside.work >= k.work,
        inside.names == k.names,
        inside.told == k.told,
        inside.ordered == k.ordered,
        inside.catalog == k.catalog,
        hand_goes(unbound(q), k, inside),
        k.given@.len() <= inside.given@.len(),
        inside.given@.take(k.given@.len() as int) == k.given@,
        ready(q, w, k, inside) ==> given_holds(
            inside.given@,
            entered(q, e).given,
            moment(q, inside.s.named()),
        ),
        after == (Kql { given: after.given, ..done }),
        k.given@.len() <= done.given@.len() ==> after.given@ == done.given@.take(
            k.given@.len() as int,
        ),
    ensures
        goes_with(unbound(q), k, after),
        ready(q, w, k, after) ==> means(r, q, w, at, e),
{
    let there = entered(q, e);
    let v = body_value(c);
    assert(asks(there, w, at));
    assert(unbound(there) == unbound(q));
    assert(at_hand(hand(inside), unbound(there)));
    assert(goes_with(unbound(q), inside, done));
    lemma_ends(k, inside, done, after, q, w, there);
    if ready(q, w, k, after) {
        assert(means(r, there, w, at, v));
        if let Expressed::Test(p) = r {
            lemma_call_as_test(q, w, at, e, there, v, p);
        }
    }
}

/// What the walk is at the end of a call, and that its body is walked ready.
proof fn lemma_ends(k: Kql, inside: Kql, done: Kql, after: Kql, q: Asked, w: World, there: Asked)
    requires
        there.env == q.env,
        there.own == q.own,
        there.now == q.now,
        there.row == q.row,
        there.events == q.events,
        inside.s.follows() == k.s.follows(),
        extends(k.s.named(), inside.s.named()),
        all_apart(k.s.named()) ==> all_apart(inside.s.named()),
        inside.s.large().len() >= k.s.large().len(),
        inside.work >= k.work,
        inside.names == k.names,
        inside.told == k.told,
        inside.ordered == k.ordered,
        inside.catalog == k.catalog,
        hand_goes(unbound(q), k, inside),
        k.given@.len() <= inside.given@.len(),
        inside.given@.take(k.given@.len() as int) == k.given@,
        goes_with(unbound(q), inside, done),
        after == (Kql { given: after.given, ..done }),
        k.given@.len() <= done.given@.len() ==> after.given@ == done.given@.take(
            k.given@.len() as int,
        ),
        ready(q, w, k, inside) ==> given_holds(
            inside.given@,
            there.given,
            moment(q, inside.s.named()),
        ),
    ensures
        goes_with(unbound(q), k, after),
        ready(q, w, k, after) ==> ready(there, w, inside, done),
{
    assert(after.given@ == k.given@);
    if at_hand(hand(k), unbound(q)) {
        assert(at_hand(hand(inside), unbound(q)));
        assert(at_hand(hand(done), unbound(q)));
        assert(hand(after) == hand(done));
    }
    if ready(q, w, k, after) {
        lemma_fewer_plans(inside.s.named(), done.s.named(), w);
        assert(ready(q, w, k, inside));
        assert(moment(there, inside.s.named()) == moment(q, inside.s.named()));
    }
}

/// What is covered of such a call, and what it means.
proof fn lemma_a_covered_call(q: Asked, e: Expr, c: Call)
    requires
        e.says == Says::Call(c),
        own_function(c) is Some,
        covered(q, e),
    ensures
        covers_own(q, e),
        fits_call(q, c),
        entered(q, e).given == bound_call(q, c, own_function(c)->0.takes@.len(), 0),
        own_function(c)->0.body matches Body::Value(v) && {
            let there = entered(q, e);
            &&& covered(there, v)
            &&& meaning::value(q, e) == meaning::value(there, v)
            &&& type_of(q, e) == type_of(there, v)
            &&& constant(there, v) is None
        },
{
    let there = entered(q, e);
    let v = body_value(c);
    assert(covers_own(q, e));
    assert(inside(there) == there);
    assert(outside(there) == (Asked { given: there.given, ..outside(q) }));
    assert(!meaning::is_test(e));
    assert(meaning::value(q, e) == meaning::plain(q, e));
    assert(meaning::plain(q, e) == meaning::call(q, e));
    assert(meaning::call(q, e) == meaning::value(outside(there), v));
}

/// A predicate that the body of a call comes to as a test is one of the call: the call is no
/// test by its shape, so what it comes to as one is read from its value, and a body that is a
/// test has a value for each truth value that it comes to.
proof fn lemma_call_as_test(
    q: Asked,
    w: World,
    at: Scope,
    e: Expr,
    there: Asked,
    v: Expr,
    p: Predicate,
)
    requires
        !meaning::is_test(e),
        type_of(q, e) == Type::Bool,
        constant(q, e) is None,
        meaning::value(q, e) == meaning::value(there, v),
        type_of(there, v) == Type::Bool,
        means(Expressed::Test(p), there, w, at, v),
    ensures
        means(Expressed::Test(p), q, w, at, e),
{
    let (had, has) = (test_may(there, v), test_may(q, e));
    assert forall|t: Fate<Truth>| #[trigger] had(t) implies has(t) by {
        if meaning::is_test(v) {
            let m = meaning::shaped(there, v);
            assert(had == m);
            assert(told_value(m)(as_value(t)));
        }
    }
    lemma_wider_may_be(w, p, at, had, has);
}

/// The walk of such a call, as an expression.
pub(in crate::kql) proof fn lemma_own_call(
    k: Kql,
    row: Row,
    after: Kql,
    row1: Row,
    e: Expr,
    c: Call,
    r: Expressed,
)
    requires
        e.says == Says::Call(c),
        row1 == row,
        walks_own(k, row, after, c, r),
    ensures
        walks(k, row, after, row1, e, r),
{
}

// ------------------------------------------------------------------ that it covers something
/// So is the name of a parameter, outside every row.
proof fn check_a_parameter_is_covered(q: Asked, v: Expr, n: nat)
    requires
        q.columns.len() == 0,
        v.says matches Says::Name(name) && (name.stands matches Stands::Given(k) && k == n),
        q.given.dom().contains(n),
        q.given[n] matches Bound::Value(_, _, None),
    ensures
        covered(q, v),
        reads_no_row(q, v),
        !meaning::is_test(v),
        constant(q, v) is None,
        type_of(q, v) == q.given[n]->Value_1,
        meaning::value(q, v) == q.given[n]->Value_0,
{
}

/// A call means what its function's body does.
proof fn check_a_call_is_its_body(q: Asked, e: Expr, c: Call, v: Expr)
    requires
        e.says == Says::Call(c),
        own_function(c) matches Some(f) && f.body == Body::Value(v),
        !meaning::is_test(v),
    ensures
        type_of(q, e) == type_of(declared_in(q, c), v),
        meaning::value(q, e) == meaning::value(outside(entered(q, e)), v),
{
    assert(!meaning::is_test(e));
    assert(meaning::value(q, e) == meaning::plain(q, e));
    assert(meaning::plain(q, e) == meaning::call(q, e));
    assert(type_of(q, e) == meaning::call_type(q, e));
}

/// Of what the type of a call's body is asked.
spec fn declared_in(q: Asked, c: Call) -> Asked {
    let f = own_function(c)->0;
    Asked { given: meaning::declared(q, f, f.takes@.len()), ..outside(q) }
}

/// What is covered is met: `f(a)`, `a` a column of whole numbers and `f` a function that gives its one
/// parameter, a `long`, is, and is that column's value.
proof fn check_a_call_is_covered(q: Asked, e: Expr, c: Call, f: Function, a: Expr, v: Expr)
    requires
        q.group is None,
        e.says == Says::Call(c),
        own_function(c) == Some(f),
        c.args@ == seq![Argument::Of(a)],
        a.says matches Says::Name(name) && found(q.columns, name.text@) == Some(Type::Long)
            && doubled(name.text@) == name.text@,
        f.takes@.len() == 1,
        !f.takes@[0].is_table,
        f.takes@[0].ty == Some(Type::Long),
        f.lets@.len() == 0,
        f.body == Body::Value(v),
        v.says matches Says::Name(name) && name.stands == Stands::Given(f.takes@[0].number),
    ensures
        covered(q, e),
        type_of(q, e) == Type::Long,
        meaning::value(q, e) == meaning::value(q, a),
{
    let there = entered(q, e);
    let n = f.takes@[0].number as nat;
    assert(covered(q, a));
    assert(!meaning::is_test(a));
    reveal_with_fuel(meaning::positional, 2);
    reveal_with_fuel(bound_call, 2);
    assert(is_apart(f)) by {
        reveal(is_apart);
    }
    lemma_parameter(q, c, 0, a);
    assert(there.given[n] == Bound::Value(meaning::value(q, a), Type::Long, constant(q, a)));
    assert(constant(q, a) is None);
    check_a_parameter_is_covered(there, v, n);
    check_a_call_is_its_body(q, e, c, v);
    reveal_with_fuel(meaning::declared, 2);
    check_a_parameter_is_covered(declared_in(q, c), v, n);
    assert(c.args@[0] == Argument::Of(a));
    assert(covers_own(q, e));
}

/// So is a function whose body is a test: `f()`, of a function that compares, is covered, and is
/// what its body is.
proof fn check_a_test_in_a_function_is_covered(q: Asked, e: Expr, c: Call, f: Function, v: Expr)
    requires
        e.says == Says::Call(c),
        own_function(c) == Some(f),
        c.args@.len() == 0,
        f.takes@.len() == 0,
        f.lets@.len() == 0,
        f.body == Body::Value(v),
        meaning::is_test(v),
        covered(entered(q, e), v),
        reads_no_row(entered(q, e), v),
    ensures
        covered(q, e),
        type_of(q, e) == Type::Bool,
        meaning::value(q, e) == meaning::value(outside(entered(q, e)), v),
{
    assert(is_apart(f)) by {
        reveal(is_apart);
    }
    assert(!meaning::is_test(e));
    assert(meaning::value(q, e) == meaning::plain(q, e));
    assert(meaning::plain(q, e) == meaning::call(q, e));
    assert(type_of(q, e) == meaning::call_type(q, e));
    assert(covers_own(q, e));
}

} // verus!
