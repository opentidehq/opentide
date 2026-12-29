//! The chain of `some` that a script is: what it goes through, by name, and what
//! the whole of it answers.
//!
//! Only ghost code: a normal build has none of it.
use super::Bound;
use crate::called::made_call;
use crate::eql::meaning::values::{are_picks, is_value, picked};
use crate::eql::meaning::{Asked, column_of, read_as, value_of};
use crate::form::Value as _;
use crate::form::{Predicate, Term};
use crate::indexed::some_value;
use crate::made::{plainly, says, says_term};
use crate::told::{
    alike, gives, lemma_present_tells, lemma_settle_tells, lemma_some_tells, tells, there,
    true_when, worth,
};
use opentide_semantics::env::Scope;
use opentide_semantics::function::present;
use opentide_semantics::meaning::{World, pred, term};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Text, Value, column, listed, one};
use vstd::prelude::*;

verus! {

/// The name of the `i`-th thing a script goes through, from 0.
pub(in crate::eql) open spec fn name_of(i: int) -> Text {
    seq!['v'] + decimal((i + 1) as nat)
}

/// What a column of the row has.
pub(in crate::eql) open spec fn column_in(at: Scope, name: Text) -> Value {
    one(column(Value::Map(at.row), name))
}

/// What a name stands for in the place of a pick: `true` where the column has no
/// value and the script runs once without one.
pub(in crate::eql) open spec fn stood_in(of: Value, pick: Value) -> Value {
    if there(of) {
        pick
    } else {
        Value::Bool(true)
    }
}

/// Whether the names of a script stand for these in `here`, which is `at` with a
/// name for each of `bounds`: a value of a column is the next of `picks`, and
/// what a run has come to is what its term is worth with the names before it.
pub(in crate::eql) open spec fn named(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
) -> bool
    decreases bounds.len(),
{
    if bounds.len() == 0 {
        picks.len() == 0 && alike(here, at)
    } else {
        let n = bounds.len() - 1;
        match bounds[n] {
            Bound::Value(column) => picks.len() > 0 && some_value(
                column_in(at, column@),
                is_value(picks.last()),
            ) && exists|before: Scope|
                named(w, at, bounds.take(n), picks.drop_last(), before) && alike(
                    here,
                    #[trigger] before.element(0, name_of(n), picks.last()),
                ),
            Bound::OrNull(column) => picks.len() > 0 && picked(column_in(at, column@), picks.last())
                && exists|before: Scope|
                named(w, at, bounds.take(n), picks.drop_last(), before) && alike(
                    here,
                    #[trigger] before.element(
                        0,
                        name_of(n),
                        stood_in(column_in(at, column@), picks.last()),
                    ),
                ),
            Bound::SoFar(run) => exists|before: Scope, v: Value|
                #![trigger before.element(0, name_of(n), v)]
                named(w, at, bounds.take(n), picks, before) && !(v is Missing) && worth(
                    w,
                    run,
                    before,
                    v,
                ) && alike(here, before.element(0, name_of(n), v)),
        }
    }
}

/// The columns a script takes a value of, one for each pick.
pub(in crate::eql) open spec fn columns(bounds: Seq<Bound>) -> Seq<Text>
    decreases bounds.len(),
{
    if bounds.len() == 0 {
        Seq::empty()
    } else {
        let rest = columns(bounds.drop_last());
        match bounds.last() {
            Bound::Value(column) => rest.push(column@),
            Bound::OrNull(column) => rest.push(column@),
            Bound::SoFar(_) => rest,
        }
    }
}

/// Whether `hold` is met after the names from the `k`-th on.
pub(in crate::eql) open spec fn reaches(
    w: World,
    bounds: Seq<Bound>,
    k: int,
    here: Scope,
    picks: Seq<Value>,
    hold: spec_fn(Seq<Value>) -> bool,
) -> bool
    decreases bounds.len() - k,
{
    if k < 0 || k >= bounds.len() {
        hold(picks)
    } else {
        let name = name_of(k);
        match bounds[k] {
            Bound::Value(column) => {
                let of = column_in(here, column@);
                !(of is Missing) && exists|i: int|
                    0 <= i < listed(of).len() && reaches(
                        w,
                        bounds,
                        k + 1,
                        here.element(0, name, #[trigger] listed(of)[i]),
                        picks.push(listed(of)[i]),
                        hold,
                    )
            },
            Bound::OrNull(column) => {
                let of = column_in(here, column@);
                if there(of) {
                    exists|i: int|
                        0 <= i < listed(of).len() && reaches(
                            w,
                            bounds,
                            k + 1,
                            here.element(0, name, #[trigger] listed(of)[i]),
                            picks.push(listed(of)[i]),
                            hold,
                        )
                } else {
                    reaches(
                        w,
                        bounds,
                        k + 1,
                        here.element(0, name, Value::Bool(true)),
                        picks.push(Value::Missing),
                        hold,
                    )
                }
            },
            Bound::SoFar(run) => exists|v: Value|
                !(v is Missing) && #[trigger] worth(w, run, here, v) && reaches(
                    w,
                    bounds,
                    k + 1,
                    here.element(0, name, v),
                    picks,
                    hold,
                ),
        }
    }
}

/// Whether the module reads what each long run is named for. It does where it
/// reads the script.
pub(in crate::eql) open spec fn readable(bounds: Seq<Bound>) -> bool {
    forall|k: int|
        0 <= k < bounds.len() ==> (#[trigger] bounds[k] matches Bound::SoFar(run) ==> exists|
            x: means::Term,
        | #[trigger]
            says_term(run.formal(), x))
}

/// Whether what each long run has come to is one value wherever the names before
/// it stand for theirs.
pub(in crate::eql) open spec fn sound(w: World, at: Scope, bounds: Seq<Bound>) -> bool {
    forall|k: int, picks: Seq<Value>, here: Scope|
        0 <= k < bounds.len() && readable(bounds.take(k + 1)) && #[trigger] named(
            w,
            at,
            bounds.take(k),
            picks,
            here,
        ) ==> (bounds[k] matches Bound::SoFar(run) ==> exists|v: Value| #[trigger]
            worth(w, run, here, v))
}

/// Whether a predicate says `hold` of the picks wherever the names of a script
/// stand for them, and `hold` is true of none that the script does not go
/// through, where the module reads what its long runs are named for.
pub(in crate::eql) open spec fn answers(
    q: Asked,
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    fields: Seq<(Text, bool)>,
    holds: Predicate,
    hold: spec_fn(Seq<Value>) -> bool,
) -> bool {
    &&& readable(bounds) ==> forall|picks: Seq<Value>, here: Scope| #[trigger]
        named(w, at, bounds, picks, here) ==> true_when(w, holds, here, hold(picks))
    &&& readable(bounds) ==> forall|picks: Seq<Value>| #[trigger]
        are_picks(q, fields, picks) && hold(picks) ==> exists|here: Scope| #[trigger]
            named(w, at, bounds, picks, here)
    &&& sound(w, at, bounds)
}

/// Whether the columns of a script are those of these fields, in the row asked.
pub(in crate::eql) open spec fn of_fields(
    q: Asked,
    at: Scope,
    bounds: Seq<Bound>,
    fields: Seq<(Text, bool)>,
) -> bool {
    &&& at.row == q.row
    &&& columns(bounds) == fields.map_values(|f: (Text, bool)| column_of(read_as(q.renamed, f.0)))
}

/// What the rest of a script answers, from the `n`-th name on. A predicate that
/// is read has read every name from there on.
pub(in crate::eql) open spec fn answered_from(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    n: int,
    holds: Predicate,
    hold: spec_fn(Seq<Value>) -> bool,
) -> bool {
    readable(bounds.take(n)) ==> {
        &&& forall|picks: Seq<Value>, here: Scope| #[trigger]
            named(w, at, bounds.take(n), picks, here) ==> true_when(
                w,
                holds,
                here,
                reaches(w, bounds, n, here, picks, hold),
            )
        &&& forall|p: means::Predicate| #[trigger] says(holds.formal(), p) ==> readable(bounds)
    }
}

/// What is left of a script from the `n`-th name on answers its part of it.
pub(in crate::eql) open spec fn carried(
    bounds: Seq<Bound>,
    n: int,
    holds: Predicate,
    last: Predicate,
) -> bool {
    forall|
        q: Asked,
        w: World,
        at: Scope,
        fields: Seq<(Text, bool)>,
        hold: spec_fn(Seq<Value>) -> bool,
    | #[trigger]
        answers(q, w, at, bounds, fields, last, hold) ==> answered_from(
            w,
            at,
            bounds,
            n,
            holds,
            hold,
        )
}

/// A whole script, `r`, over what `holds` says of its names, is true exactly
/// when some picks of its fields are so.
pub(in crate::eql) open spec fn ended(bounds: Seq<Bound>, r: Predicate, holds: Predicate) -> bool {
    forall|
        q: Asked,
        w: World,
        at: Scope,
        fields: Seq<(Text, bool)>,
        hold: spec_fn(Seq<Value>) -> bool,
    |
        #![trigger answers(q, w, at, bounds, fields, holds, hold)]
        of_fields(q, at, bounds, fields) && answers(q, w, at, bounds, fields, holds, hold)
            ==> true_when(
            w,
            r,
            at,
            exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks),
        )
}

/// Scopes alike give a term the same worth.
pub(super) proof fn lemma_worth_alike(w: World, of: Term, a: Scope, b: Scope, v: Value)
    requires
        alike(a, b),
        worth(w, of, a, v),
    ensures
        worth(w, of, b, v),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        b,
        v,
    ) by {
        reveal(gives);
        assert(gives(w, x, a, v));
        assert forall|here: Scope| #[trigger] alike(here, b) implies (term(w, x, here) matches Ok(u)
            && u == v) by {
            assert(alike(here, a));
        }
    }
}

/// Scopes alike reach the same.
pub(super) proof fn lemma_reaches_alike(
    w: World,
    bounds: Seq<Bound>,
    k: int,
    a: Scope,
    b: Scope,
    picks: Seq<Value>,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        alike(a, b),
        0 <= k,
        reaches(w, bounds, k, a, picks, hold),
    ensures
        reaches(w, bounds, k, b, picks, hold),
    decreases bounds.len() - k,
{
    if k < bounds.len() {
        let name = name_of(k);
        match bounds[k] {
            Bound::Value(column) => {
                let of = column_in(a, column@);
                let i = choose|i: int|
                    0 <= i < listed(of).len() && reaches(
                        w,
                        bounds,
                        k + 1,
                        a.element(0, name, #[trigger] listed(of)[i]),
                        picks.push(listed(of)[i]),
                        hold,
                    );
                let u = listed(of)[i];
                lemma_reaches_alike(
                    w,
                    bounds,
                    k + 1,
                    a.element(0, name, u),
                    b.element(0, name, u),
                    picks.push(u),
                    hold,
                );
            },
            Bound::OrNull(column) => {
                let of = column_in(a, column@);
                if there(of) {
                    let i = choose|i: int|
                        0 <= i < listed(of).len() && reaches(
                            w,
                            bounds,
                            k + 1,
                            a.element(0, name, #[trigger] listed(of)[i]),
                            picks.push(listed(of)[i]),
                            hold,
                        );
                    let u = listed(of)[i];
                    lemma_reaches_alike(
                        w,
                        bounds,
                        k + 1,
                        a.element(0, name, u),
                        b.element(0, name, u),
                        picks.push(u),
                        hold,
                    );
                } else {
                    lemma_reaches_alike(
                        w,
                        bounds,
                        k + 1,
                        a.element(0, name, Value::Bool(true)),
                        b.element(0, name, Value::Bool(true)),
                        picks.push(Value::Missing),
                        hold,
                    );
                }
            },
            Bound::SoFar(run) => {
                let v = choose|v: Value|
                    !(v is Missing) && #[trigger] worth(w, run, a, v) && reaches(
                        w,
                        bounds,
                        k + 1,
                        a.element(0, name, v),
                        picks,
                        hold,
                    );
                lemma_worth_alike(w, run, a, b, v);
                lemma_reaches_alike(
                    w,
                    bounds,
                    k + 1,
                    a.element(0, name, v),
                    b.element(0, name, v),
                    picks,
                    hold,
                );
            },
        }
    }
}

/// Names are in the row they started in, with a pick for each column.
pub(super) proof fn lemma_named(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
)
    requires
        named(w, at, bounds, picks, here),
    ensures
        here.row == at.row,
        picks.len() == columns(bounds).len(),
        forall|i: int|
            0 <= i < picks.len() ==> picked(column_in(at, columns(bounds)[i]), #[trigger] picks[i]),
    decreases bounds.len(),
{
    reveal_with_fuel(named, 2);
    if bounds.len() > 0 {
        let n = bounds.len() - 1;
        assert(bounds.take(n) =~= bounds.drop_last());
        match bounds[n] {
            Bound::SoFar(run) => {
                let (before, v) = choose|before: Scope, v: Value|
                    #![trigger before.element(0, name_of(n), v)]
                    named(w, at, bounds.take(n), picks, before) && !(v is Missing) && worth(
                        w,
                        run,
                        before,
                        v,
                    ) && alike(here, before.element(0, name_of(n), v));
                lemma_named(w, at, bounds.take(n), picks, before);
            },
            _ => {
                let less = picks.drop_last();
                let element = match bounds[n] {
                    Bound::OrNull(column) => stood_in(column_in(at, column@), picks.last()),
                    _ => picks.last(),
                };
                let before = choose|before: Scope|
                    named(w, at, bounds.take(n), less, before) && alike(
                        here,
                        #[trigger] before.element(0, name_of(n), element),
                    );
                lemma_named(w, at, bounds.take(n), less, before);
                let all = columns(bounds);
                assert forall|i: int| 0 <= i < picks.len() implies picked(
                    column_in(at, all[i]),
                    #[trigger] picks[i],
                ) by {
                    if i < less.len() {
                        assert(picks[i] == less[i]);
                        assert(all[i] == columns(bounds.take(n))[i]);
                    }
                }
            },
        }
    }
}

/// A term that is read has one value.
pub(super) proof fn lemma_worth_one(
    w: World,
    of: Term,
    at: Scope,
    x: means::Term,
    a: Value,
    b: Value,
)
    requires
        says_term(of.formal(), x),
        worth(w, of, at, a),
        worth(w, of, at, b),
    ensures
        a == b,
{
    reveal(gives);
    assert(gives(w, x, at, a));
    assert(gives(w, x, at, b));
    assert(alike(at, at));
}

/// The columns of the first bounds are the first columns.
pub(super) proof fn lemma_columns_prefix(bounds: Seq<Bound>, k: int)
    requires
        0 <= k <= bounds.len(),
    ensures
        columns(bounds.take(k)).len() <= columns(bounds).len(),
        columns(bounds).take(columns(bounds.take(k)).len() as int) == columns(bounds.take(k)),
    decreases bounds.len(),
{
    if k == bounds.len() {
        assert(bounds.take(k) =~= bounds);
        assert(columns(bounds).take(columns(bounds).len() as int) =~= columns(bounds));
    } else {
        let less = bounds.drop_last();
        assert(less.take(k) =~= bounds.take(k));
        lemma_columns_prefix(less, k);
        let few = columns(bounds.take(k)).len() as int;
        assert(columns(bounds).take(few) =~= columns(less).take(few));
    }
}

/// The name of a long run stands for what it has come to where it is named.
pub(super) proof fn lemma_element_so_far(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
    k: int,
)
    requires
        named(w, at, bounds, picks, here),
        0 <= k < bounds.len(),
        bounds[k] is SoFar,
    ensures
        here.elements.contains_key(name_of(k)),
        columns(bounds.take(k)).len() <= picks.len(),
        bounds[k] matches Bound::SoFar(run) ==> exists|before: Scope|
            #![trigger worth(w, run, before, here.elements[name_of(k)])]
            named(w, at, bounds.take(k), picks.take(columns(bounds.take(k)).len() as int), before)
                && !(here.elements[name_of(k)] is Missing) && worth(
                w,
                run,
                before,
                here.elements[name_of(k)],
            ),
    decreases bounds.len(),
{
    reveal_with_fuel(named, 2);
    let n = bounds.len() - 1;
    let less = bounds.take(n);
    assert(less =~= bounds.drop_last());
    lemma_named(w, at, bounds, picks, here);
    lemma_columns_prefix(bounds, k);
    match bounds[n] {
        Bound::SoFar(run) => {
            let (before, v) = choose|before: Scope, v: Value|
                #![trigger before.element(0, name_of(n), v)]
                named(w, at, less, picks, before) && !(v is Missing) && worth(w, run, before, v)
                    && alike(here, before.element(0, name_of(n), v));
            lemma_named(w, at, less, picks, before);
            if k < n {
                assert(less.take(k) =~= bounds.take(k));
                lemma_element_so_far(w, at, less, picks, before, k);
                if name_of(k) == name_of(n) {
                    lemma_name(k, n);
                }
                assert(here.elements[name_of(k)] == before.elements[name_of(k)]);
            } else {
                assert(picks.take(columns(less).len() as int) =~= picks);
                assert(less =~= bounds.take(k));
                assert(here.elements[name_of(k)] == v);
                assert(worth(w, run, before, here.elements[name_of(k)]));
            }
        },
        _ => {
            let fewer = picks.drop_last();
            let element = match bounds[n] {
                Bound::OrNull(column) => stood_in(column_in(at, column@), picks.last()),
                _ => picks.last(),
            };
            let before = choose|before: Scope|
                named(w, at, less, fewer, before) && alike(
                    here,
                    #[trigger] before.element(0, name_of(n), element),
                );
            lemma_named(w, at, less, fewer, before);
            assert(less.take(k) =~= bounds.take(k));
            lemma_element_so_far(w, at, less, fewer, before, k);
            let few = columns(bounds.take(k)).len() as int;
            assert(fewer.take(few) =~= picks.take(few));
            if name_of(k) == name_of(n) {
                lemma_name(k, n);
            }
            assert(here.elements[name_of(k)] == before.elements[name_of(k)]);
        },
    }
}

/// The pick of a column that has to have a value is one of it.
pub(super) proof fn lemma_named_value(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
    k: int,
)
    requires
        named(w, at, bounds, picks, here),
        0 <= k < bounds.len(),
        bounds[k] is Value,
    ensures
        columns(bounds.take(k)).len() < picks.len(),
        bounds[k] matches Bound::Value(column) ==> some_value(
            column_in(at, column@),
            is_value(picks[columns(bounds.take(k)).len() as int]),
        ),
    decreases bounds.len(),
{
    reveal_with_fuel(named, 2);
    let n = bounds.len() - 1;
    let less = bounds.take(n);
    assert(less =~= bounds.drop_last());
    lemma_named(w, at, bounds, picks, here);
    lemma_element(w, at, bounds, picks, here, k);
    match bounds[n] {
        Bound::SoFar(run) => {
            let (before, v) = choose|before: Scope, v: Value|
                #![trigger before.element(0, name_of(n), v)]
                named(w, at, less, picks, before) && !(v is Missing) && worth(w, run, before, v)
                    && alike(here, before.element(0, name_of(n), v));
            assert(less.take(k) =~= bounds.take(k));
            lemma_named_value(w, at, less, picks, before, k);
        },
        _ => {
            let fewer = picks.drop_last();
            let element = match bounds[n] {
                Bound::OrNull(column) => stood_in(column_in(at, column@), picks.last()),
                _ => picks.last(),
            };
            let before = choose|before: Scope|
                named(w, at, less, fewer, before) && alike(
                    here,
                    #[trigger] before.element(0, name_of(n), element),
                );
            lemma_named(w, at, less, fewer, before);
            if k < n {
                assert(less.take(k) =~= bounds.take(k));
                lemma_named_value(w, at, less, fewer, before, k);
            } else {
                lemma_named(w, at, less, fewer, before);
                assert(less =~= bounds.take(k));
                assert(picks[fewer.len() as int] == picks.last());
            }
        },
    }
}

/// Whether each pick is one the script goes through: of a column it takes a
/// value of, one of its values, and where it also runs without one, also `null`.
pub(in crate::eql) open spec fn gone_through(
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
) -> bool
    decreases bounds.len(),
{
    if bounds.len() == 0 {
        picks.len() == 0
    } else {
        match bounds.last() {
            Bound::Value(column) => picks.len() > 0 && some_value(
                column_in(at, column@),
                is_value(picks.last()),
            ) && gone_through(at, bounds.drop_last(), picks.drop_last()),
            Bound::OrNull(column) => picks.len() > 0 && picked(column_in(at, column@), picks.last())
                && gone_through(at, bounds.drop_last(), picks.drop_last()),
            // What a long run has come to is not told by a pick.
            Bound::SoFar(_) => false,
        }
    }
}

/// Without a long run, names stand for any picks the script goes through: the
/// second condition of [`answers`].
pub(in crate::eql) proof fn lemma_named_exists(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
)
    requires
        gone_through(at, bounds, picks),
    ensures
        exists|here: Scope| #[trigger] named(w, at, bounds, picks, here),
    decreases bounds.len(),
{
    reveal_with_fuel(named, 2);
    if bounds.len() == 0 {
        assert(named(w, at, bounds, picks, at));
    } else {
        let n = bounds.len() - 1;
        let less = bounds.take(n);
        let fewer = picks.drop_last();
        assert(less =~= bounds.drop_last());
        lemma_named_exists(w, at, less, fewer);
        let before = choose|before: Scope| #[trigger] named(w, at, less, fewer, before);
        let element = match bounds[n] {
            Bound::OrNull(column) => stood_in(column_in(at, column@), picks.last()),
            _ => picks.last(),
        };
        let here = before.element(0, name_of(n), element);
        assert(alike(here, here));
        assert(named(w, at, bounds, picks, here));
    }
}

/// No two names of a script are one.
proof fn lemma_name(i: int, j: int)
    requires
        0 <= i,
        0 <= j,
        name_of(i) == name_of(j),
    ensures
        i == j,
{
    opentide_semantics::written::lemma_decimal((i + 1) as nat);
    opentide_semantics::written::lemma_decimal((j + 1) as nat);
    assert(decimal((i + 1) as nat) =~= name_of(i).skip(1));
    assert(decimal((j + 1) as nat) =~= name_of(j).skip(1));
}

/// The name of a value of a column stands for its pick, however many names come
/// after it.
pub(super) proof fn lemma_element(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
    k: int,
)
    requires
        named(w, at, bounds, picks, here),
        0 <= k < bounds.len(),
    ensures
        here.row == at.row,
        !(bounds[k] is SoFar) ==> columns(bounds.take(k)).len() < picks.len(),
        here.elements.contains_key(name_of(k)),
        bounds[k] is Value ==> here.elements[name_of(k)] == picks[columns(
            bounds.take(k),
        ).len() as int],
        bounds[k] matches Bound::OrNull(column) ==> here.elements[name_of(k)] == stood_in(
            column_in(at, column@),
            picks[columns(bounds.take(k)).len() as int],
        ),
    decreases bounds.len(),
{
    reveal_with_fuel(named, 2);
    let n = bounds.len() - 1;
    let less = bounds.take(n);
    assert(less =~= bounds.drop_last());
    lemma_named(w, at, bounds, picks, here);
    match bounds[n] {
        Bound::SoFar(run) => {
            let (before, v) = choose|before: Scope, v: Value|
                #![trigger before.element(0, name_of(n), v)]
                named(w, at, less, picks, before) && !(v is Missing) && worth(w, run, before, v)
                    && alike(here, before.element(0, name_of(n), v));
            lemma_named(w, at, less, picks, before);
            if k < n {
                assert(less.take(k) =~= bounds.take(k));
                lemma_element(w, at, less, picks, before, k);
                if name_of(k) == name_of(n) {
                    lemma_name(k, n);
                }
            }
        },
        _ => {
            let fewer = picks.drop_last();
            let element = match bounds[n] {
                Bound::OrNull(column) => stood_in(column_in(at, column@), picks.last()),
                _ => picks.last(),
            };
            let before = choose|before: Scope|
                named(w, at, less, fewer, before) && alike(
                    here,
                    #[trigger] before.element(0, name_of(n), element),
                );
            lemma_named(w, at, less, fewer, before);
            if k < n {
                assert(less.take(k) =~= bounds.take(k));
                lemma_element(w, at, less, fewer, before, k);
                if name_of(k) == name_of(n) {
                    lemma_name(k, n);
                }
            }
        },
    }
}

/// The pick of a column is one of it, or `null` where it has none.
pub(super) proof fn lemma_named_picked(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    picks: Seq<Value>,
    here: Scope,
    k: int,
)
    requires
        named(w, at, bounds, picks, here),
        0 <= k < bounds.len(),
    ensures
        bounds[k] matches Bound::OrNull(column) ==> picked(
            column_in(at, column@),
            picks[columns(bounds.take(k)).len() as int],
        ),
{
    lemma_named(w, at, bounds, picks, here);
    lemma_element(w, at, bounds, picks, here, k);
    lemma_columns_at(bounds, k);
}

/// The column of a bound stands among the columns after those before it.
proof fn lemma_columns_at(bounds: Seq<Bound>, k: int)
    requires
        0 <= k < bounds.len(),
    ensures
        bounds[k] matches Bound::OrNull(column) ==> columns(bounds.take(k)).len() < columns(
            bounds,
        ).len() && columns(bounds)[columns(bounds.take(k)).len() as int] == column@,
    decreases bounds.len(),
{
    let n = bounds.len() - 1;
    assert(bounds.take(n) =~= bounds.drop_last());
    if k < n {
        assert(bounds.drop_last().take(k) =~= bounds.take(k));
        lemma_columns_at(bounds.drop_last(), k);
    } else {
        assert(bounds.take(k) =~= bounds.drop_last());
    }
}

/// One name more: from names that stand in `here`, what the `k`-th bound goes
/// through stands for the name after them.
proof fn lemma_named_more(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    k: int,
    picks: Seq<Value>,
    here: Scope,
    then: Scope,
    v: Value,
)
    requires
        0 <= k < bounds.len(),
        named(w, at, bounds.take(k), picks, here),
    ensures
        bounds[k] matches Bound::Value(column) ==> (some_value(column_in(at, column@), is_value(v))
            && alike(then, here.element(0, name_of(k), v))) ==> named(
            w,
            at,
            bounds.take(k + 1),
            picks.push(v),
            then,
        ),
        bounds[k] matches Bound::OrNull(column) ==> (picked(column_in(at, column@), v) && alike(
            then,
            here.element(0, name_of(k), stood_in(column_in(at, column@), v)),
        )) ==> named(w, at, bounds.take(k + 1), picks.push(v), then),
        bounds[k] matches Bound::SoFar(run) ==> (!(v is Missing) && worth(w, run, here, v) && alike(
            then,
            here.element(0, name_of(k), v),
        )) ==> named(w, at, bounds.take(k + 1), picks, then),
{
    let more = bounds.take(k + 1);
    assert(more.take(k) =~= bounds.take(k));
    assert(more[k] == bounds[k]);
    assert(picks.push(v).drop_last() =~= picks);
}

/// What is reached is reached with names for all.
proof fn lemma_reaches_named(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    k: int,
    picks: Seq<Value>,
    here: Scope,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        0 <= k <= bounds.len(),
        named(w, at, bounds.take(k), picks, here),
        reaches(w, bounds, k, here, picks, hold),
    ensures
        exists|all: Seq<Value>, last: Scope| #[trigger]
            named(w, at, bounds, all, last) && hold(all),
    decreases bounds.len() - k,
{
    if k == bounds.len() {
        assert(bounds.take(k) =~= bounds);
    } else {
        lemma_named(w, at, bounds.take(k), picks, here);
        let name = name_of(k);
        match bounds[k] {
            Bound::Value(column) => {
                let of = column_in(here, column@);
                let i = choose|i: int|
                    0 <= i < listed(of).len() && reaches(
                        w,
                        bounds,
                        k + 1,
                        here.element(0, name, #[trigger] listed(of)[i]),
                        picks.push(listed(of)[i]),
                        hold,
                    );
                let u = listed(of)[i];
                assert(is_value(u)(listed(of)[i]));
                lemma_named_more(w, at, bounds, k, picks, here, here.element(0, name, u), u);
                lemma_reaches_named(
                    w,
                    at,
                    bounds,
                    k + 1,
                    picks.push(u),
                    here.element(0, name, u),
                    hold,
                );
            },
            Bound::OrNull(column) => {
                let of = column_in(here, column@);
                if there(of) {
                    let i = choose|i: int|
                        0 <= i < listed(of).len() && reaches(
                            w,
                            bounds,
                            k + 1,
                            here.element(0, name, #[trigger] listed(of)[i]),
                            picks.push(listed(of)[i]),
                            hold,
                        );
                    let u = listed(of)[i];
                    assert(is_value(u)(listed(of)[i]));
                    lemma_named_more(w, at, bounds, k, picks, here, here.element(0, name, u), u);
                    lemma_reaches_named(
                        w,
                        at,
                        bounds,
                        k + 1,
                        picks.push(u),
                        here.element(0, name, u),
                        hold,
                    );
                } else {
                    let then = here.element(0, name, Value::Bool(true));
                    lemma_named_more(w, at, bounds, k, picks, here, then, Value::Missing);
                    lemma_reaches_named(
                        w,
                        at,
                        bounds,
                        k + 1,
                        picks.push(Value::Missing),
                        then,
                        hold,
                    );
                }
            },
            Bound::SoFar(run) => {
                let v = choose|v: Value|
                    !(v is Missing) && #[trigger] worth(w, run, here, v) && reaches(
                        w,
                        bounds,
                        k + 1,
                        here.element(0, name, v),
                        picks,
                        hold,
                    );
                lemma_named_more(w, at, bounds, k, picks, here, here.element(0, name, v), v);
                lemma_reaches_named(w, at, bounds, k + 1, picks, here.element(0, name, v), hold);
            },
        }
    }
}

/// What is reached from names is reached from the start.
proof fn lemma_reaches_start(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    k: int,
    picks: Seq<Value>,
    here: Scope,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        0 <= k <= bounds.len(),
        named(w, at, bounds.take(k), picks, here),
        reaches(w, bounds, k, here, picks, hold),
    ensures
        reaches(w, bounds, 0, at, Seq::empty(), hold),
    decreases k,
{
    if k == 0 {
        assert(picks =~= Seq::<Value>::empty());
        lemma_reaches_alike(w, bounds, 0, here, at, picks, hold);
    } else {
        let n = k - 1;
        let some = bounds.take(k);
        assert(some.take(n) =~= bounds.take(n));
        assert(some[n] == bounds[n]);
        let name = name_of(n);
        match bounds[n] {
            Bound::Value(column) => {
                let less = picks.drop_last();
                let u = picks.last();
                let before = choose|before: Scope|
                    named(w, at, some.take(n), less, before) && alike(
                        here,
                        #[trigger] before.element(0, name_of(n), u),
                    );
                lemma_named(w, at, bounds.take(n), less, before);
                lemma_reaches_alike(w, bounds, k, here, before.element(0, name, u), picks, hold);
                assert(picks =~= less.push(u));
                let of = column_in(before, column@);
                let i = choose|i: int|
                    0 <= i < listed(of).len() && is_value(u)(#[trigger] listed(of)[i]);
                assert(reaches(
                    w,
                    bounds,
                    n + 1,
                    before.element(0, name, listed(of)[i]),
                    less.push(listed(of)[i]),
                    hold,
                ));
                lemma_reaches_start(w, at, bounds, n, less, before, hold);
            },
            Bound::OrNull(column) => {
                let less = picks.drop_last();
                let u = picks.last();
                let element = stood_in(column_in(at, column@), u);
                let before = choose|before: Scope|
                    named(w, at, some.take(n), less, before) && alike(
                        here,
                        #[trigger] before.element(0, name_of(n), element),
                    );
                lemma_named(w, at, bounds.take(n), less, before);
                lemma_reaches_alike(
                    w,
                    bounds,
                    k,
                    here,
                    before.element(0, name, element),
                    picks,
                    hold,
                );
                assert(picks =~= less.push(u));
                let of = column_in(before, column@);
                if there(of) {
                    let i = choose|i: int|
                        0 <= i < listed(of).len() && is_value(u)(#[trigger] listed(of)[i]);
                    assert(reaches(
                        w,
                        bounds,
                        n + 1,
                        before.element(0, name, listed(of)[i]),
                        less.push(listed(of)[i]),
                        hold,
                    ));
                } else {
                    assert(u == Value::Missing);
                }
                lemma_reaches_start(w, at, bounds, n, less, before, hold);
            },
            Bound::SoFar(run) => {
                let (before, v) = choose|before: Scope, v: Value|
                    #![trigger before.element(0, name_of(n), v)]
                    named(w, at, some.take(n), picks, before) && !(v is Missing) && worth(
                        w,
                        run,
                        before,
                        v,
                    ) && alike(here, before.element(0, name_of(n), v));
                lemma_reaches_alike(w, bounds, k, here, before.element(0, name, v), picks, hold);
                lemma_reaches_start(w, at, bounds, n, picks, before, hold);
            },
        }
    }
}

/// The start of a script answers that some picks of its fields are so.
pub(super) proof fn lemma_answers(
    q: Asked,
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    fields: Seq<(Text, bool)>,
    holds: Predicate,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        of_fields(q, at, bounds, fields),
        answers(q, w, at, bounds, fields, holds, hold),
        readable(bounds),
    ensures
        reaches(w, bounds, 0, at, Seq::empty(), hold) == exists|picks: Seq<Value>| #[trigger]
            are_picks(q, fields, picks) && hold(picks),
{
    assert(bounds.take(0) =~= Seq::<Bound>::empty());
    assert(named(w, at, bounds.take(0), Seq::empty(), at));
    if reaches(w, bounds, 0, at, Seq::empty(), hold) {
        lemma_reaches_named(w, at, bounds, 0, Seq::empty(), at, hold);
        let (all, last) = choose|all: Seq<Value>, last: Scope| #[trigger]
            named(w, at, bounds, all, last) && hold(all);
        lemma_named(w, at, bounds, all, last);
        let columns = columns(bounds);
        assert(columns.len() == fields.len());
        assert forall|i: int| 0 <= i < fields.len() implies picked(
            value_of(q, fields[i].0),
            #[trigger] all[i],
        ) by {
            assert(columns[i] == column_of(read_as(q.renamed, fields[i].0)));
        }
        assert(are_picks(q, fields, all));
    }
    if exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks) {
        let picks = choose|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks);
        let here = choose|here: Scope| #[trigger] named(w, at, bounds, picks, here);
        assert(bounds.take(bounds.len() as int) =~= bounds);
        lemma_reaches_start(w, at, bounds, bounds.len() as int, picks, here, hold);
    }
}

/// With no names left, the script answers what it was given.
pub(super) proof fn lemma_answered_last(bounds: Seq<Bound>, holds: Predicate)
    ensures
        carried(bounds, bounds.len() as int, holds, holds),
{
    assert(bounds.take(bounds.len() as int) =~= bounds);
}

/// One name more carries the script's answer.
pub(super) proof fn lemma_carried_step(
    bounds: Seq<Bound>,
    n: int,
    of: Term,
    name: Text,
    meets: Predicate,
    r: Predicate,
    last: Predicate,
)
    requires
        0 <= n < bounds.len(),
        name == name_of(n),
        goes_through(bounds[n], of),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Some(x, element, q) && says_term(
                of.formal(),
                x,
            ) && element == name && says(meets.formal(), *q)),
        carried(bounds, n + 1, meets, last),
    ensures
        carried(bounds, n, r, last),
{
    assert forall|
        q: Asked,
        w: World,
        at: Scope,
        fields: Seq<(Text, bool)>,
        hold: spec_fn(Seq<Value>) -> bool,
    | #[trigger]
        answers(q, w, at, bounds, fields, last, hold) implies answered_from(
        w,
        at,
        bounds,
        n,
        r,
        hold,
    ) by {
        lemma_answered_step(w, at, bounds, n, of, name, meets, r, hold);
    }
}

/// From the first name on, settled where there is one, it is the whole answer.
pub(super) proof fn lemma_ended(bounds: Seq<Bound>, all: Predicate, r: Predicate, last: Predicate)
    requires
        carried(bounds, 0, all, last),
        bounds.len() == 0 ==> r == all,
        bounds.len() > 0 ==> forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Settle(q) && says(
                all.formal(),
                *q,
            )),
    ensures
        ended(bounds, r, last),
{
    assert forall|
        q: Asked,
        w: World,
        at: Scope,
        fields: Seq<(Text, bool)>,
        hold: spec_fn(Seq<Value>) -> bool,
    |
        #![trigger answers(q, w, at, bounds, fields, last, hold)]
        of_fields(q, at, bounds, fields) && answers(
            q,
            w,
            at,
            bounds,
            fields,
            last,
            hold,
        ) implies true_when(
        w,
        r,
        at,
        exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks),
    ) by {
        let found = exists|picks: Seq<Value>| #[trigger] are_picks(q, fields, picks) && hold(picks);
        assert(bounds.take(0) =~= Seq::<Bound>::empty());
        assert(named(w, at, bounds.take(0), Seq::empty(), at));
        assert(readable(bounds.take(0)));
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            at,
            found,
        ) by {
            if bounds.len() > 0 {
                assert(says(all.formal(), *p->Settle_0));
            } else {
                assert(says(all.formal(), p));
            }
            assert(readable(bounds));
            lemma_answers(q, w, at, bounds, fields, last, hold);
            assert(true_when(w, all, at, found));
            if bounds.len() > 0 {
                lemma_settle_tells(w, *p->Settle_0, at, found);
            }
        }
    }
}

/// Whether a list term of a script is what the `n`-th bound goes through.
pub(in crate::eql) open spec fn goes_through(bound: Bound, of: Term) -> bool {
    match bound {
        Bound::Value(column) => forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Field(column@, None),
        Bound::OrNull(column) => forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> or_true(x, column@),
        Bound::SoFar(run) => made_call(of, means::Function::List, seq![run]),
    }
}

/// Whether a term is a column, or `true` where it has no value.
pub(in crate::eql) open spec fn or_true(x: means::Term, column: Text) -> bool {
    x matches means::Term::Choose(cases, other) && cases.len() == 1 && cases[0].0
        == means::Predicate::Present(means::Term::Field(column, None), means::Choice::Set(false))
        && cases[0].1 == means::Term::Field(column, None) && (other matches Some(one) && *one
        == means::Term::Const(Value::Bool(true)))
}

/// A column that is there, or `true`.
proof fn lemma_or_true(w: World, x: means::Term, column: Text, at: Scope)
    requires
        or_true(x, column),
    ensures
        gives(
            w,
            x,
            at,
            if there(column_in(at, column)) {
                column_in(at, column)
            } else {
                Value::Bool(true)
            },
        ),
{
    let of = column_in(at, column);
    let field = means::Term::Field(column, None);
    let cases = x->Choose_0;
    let other = x->Choose_1;
    let v = if there(of) {
        of
    } else {
        Value::Bool(true)
    };
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, x, here) matches Ok(u)
        && u == v) by {
        opentide_semantics::spelled::lemma_choose(w, cases, other, here);
        let first = here.part(0);
        assert(alike(first, at));
        assert(column_in(first, column) == of);
        crate::told::lemma_plain_gives(w, field, first, of);
        lemma_present_tells(w, field, first, of);
        reveal(tells);
        reveal(gives);
        assert(alike(first, first));
        assert(term(w, field, first) == Ok::<Value, opentide_semantics::env::Stop>(of));
        crate::told::lemma_plain_gives(
            w,
            means::Term::Const(Value::Bool(true)),
            here.part(1),
            Value::Bool(true),
        );
        assert(alike(here.part(1), here.part(1)));
        reveal_with_fuel(opentide_semantics::meaning::first_case, 3);
    }
    reveal(gives);
}

/// One name more: a `some` over what the `n`-th bound goes through.
proof fn lemma_answered_step(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    n: int,
    of: Term,
    name: Text,
    meets: Predicate,
    r: Predicate,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        0 <= n < bounds.len(),
        name == name_of(n),
        sound(w, at, bounds),
        goes_through(bounds[n], of),
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Some(x, element, q) && says_term(
                of.formal(),
                x,
            ) && element == name && says(meets.formal(), *q)),
        answered_from(w, at, bounds, n + 1, meets, hold),
    ensures
        answered_from(w, at, bounds, n, r, hold),
{
    if readable(bounds.take(n)) {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies readable(
            bounds,
        ) by {
            let x = p->Some_0;
            lemma_readable_more(bounds, n, of, x);
            assert(says(meets.formal(), *p->Some_2));
        }
        assert forall|picks: Seq<Value>, here: Scope| #[trigger]
            named(w, at, bounds.take(n), picks, here) implies true_when(
            w,
            r,
            here,
            reaches(w, bounds, n, here, picks, hold),
        ) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
                w,
                p,
                here,
                reaches(w, bounds, n, here, picks, hold),
            ) by {
                lemma_answered_one(w, at, bounds, n, of, name, meets, p, picks, here, hold);
            }
        }
    }
}

/// The same of one reading of it, in one place.
proof fn lemma_answered_one(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    n: int,
    of: Term,
    name: Text,
    meets: Predicate,
    p: means::Predicate,
    picks: Seq<Value>,
    here: Scope,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        0 <= n < bounds.len(),
        name == name_of(n),
        sound(w, at, bounds),
        goes_through(bounds[n], of),
        p matches means::Predicate::Some(x, element, q) && says_term(of.formal(), x) && element
            == name && says(meets.formal(), *q),
        answered_from(w, at, bounds, n + 1, meets, hold),
        readable(bounds.take(n)),
        named(w, at, bounds.take(n), picks, here),
    ensures
        tells(w, p, here, reaches(w, bounds, n, here, picks, hold)),
{
    let x = p->Some_0;
    let q = *p->Some_2;
    lemma_named(w, at, bounds.take(n), picks, here);
    lemma_readable_more(bounds, n, of, x);
    match bounds[n] {
        Bound::Value(column) => {
            let v = column_in(here, column@);
            crate::told::lemma_plain_gives(w, x, here, v);
            let after = |u: Value|
                reaches(w, bounds, n + 1, here.element(0, name, u), picks.push(u), hold);
            assert forall|i: int, s: Scope|
                0 <= i < listed(v).len() && alike(s, here) && !(v is Missing) implies tells(
                w,
                q,
                #[trigger] s.element(i as nat, name, listed(v)[i]),
                after(listed(v)[i]),
            ) by {
                let u = listed(v)[i];
                let then = s.element(i as nat, name, u);
                assert(is_value(u)(listed(v)[i]));
                lemma_named_more(w, at, bounds, n, picks, here, then, u);
                lemma_meets(w, at, bounds, n + 1, meets, q, picks.push(u), then, hold);
                lemma_moved(w, bounds, n + 1, then, here.element(0, name, u), picks.push(u), hold);
            }
            lemma_some_of_values(w, x, name, q, here, v, after);
        },
        Bound::OrNull(column) => {
            let c = column_in(here, column@);
            let v = if there(c) {
                c
            } else {
                Value::Bool(true)
            };
            lemma_or_true(w, x, column@, here);
            let after = |u: Value|
                reaches(
                    w,
                    bounds,
                    n + 1,
                    here.element(0, name, u),
                    picks.push(
                        if there(c) {
                            u
                        } else {
                            Value::Missing
                        },
                    ),
                    hold,
                );
            assert forall|i: int, s: Scope|
                0 <= i < listed(v).len() && alike(s, here) && !(v is Missing) implies tells(
                w,
                q,
                #[trigger] s.element(i as nat, name, listed(v)[i]),
                after(listed(v)[i]),
            ) by {
                let u = listed(v)[i];
                let then = s.element(i as nat, name, u);
                let pick = if there(c) {
                    u
                } else {
                    Value::Missing
                };
                if there(c) {
                    assert(is_value(u)(listed(c)[i]));
                }
                lemma_named_more(w, at, bounds, n, picks, here, then, pick);
                lemma_meets(w, at, bounds, n + 1, meets, q, picks.push(pick), then, hold);
                lemma_moved(
                    w,
                    bounds,
                    n + 1,
                    then,
                    here.element(0, name, u),
                    picks.push(pick),
                    hold,
                );
            }
            lemma_some_of_values(w, x, name, q, here, v, after);
            if !there(c) {
                assert(listed(v) =~= seq![Value::Bool(true)]);
                assert(listed(v)[0] == Value::Bool(true));
                assert(after(listed(v)[0]) == reaches(w, bounds, n, here, picks, hold));
            }
        },
        Bound::SoFar(run) => {
            let v0 = choose|v: Value| #[trigger] worth(w, run, here, v);
            assert(x matches means::Term::Call(g, xs, false) && g == means::Function::List
                && crate::made::terms_say(crate::made::each(seq![run]), xs));
            let xs = x->Call_1;
            let values = seq![v0];
            crate::called::lemma_arguments_give(w, seq![run], xs, here, values);
            let made = Value::List(present(values));
            assert forall|s: Scope| #[trigger]
                alike(s, here) implies opentide_semantics::function::call(
                w.env,
                means::Function::List,
                values,
                false,
                opentide_semantics::spelled::inner_of(w, means::Function::List, s),
            ) == Ok::<Value, opentide_semantics::env::Stop>(made) by {
                reveal(opentide_semantics::function::call);
            }
            crate::called::lemma_call_gives(w, means::Function::List, xs, here, values, made);
            let after = |u: Value| reaches(w, bounds, n + 1, here.element(0, name, u), picks, hold);
            assert forall|i: int, s: Scope|
                0 <= i < listed(made).len() && alike(s, here) && !(made is Missing) implies tells(
                w,
                q,
                #[trigger] s.element(i as nat, name, listed(made)[i]),
                after(listed(made)[i]),
            ) by {
                lemma_present_one(v0);
                let u = listed(made)[i];
                let then = s.element(i as nat, name, u);
                lemma_named_more(w, at, bounds, n, picks, here, then, u);
                lemma_meets(w, at, bounds, n + 1, meets, q, picks, then, hold);
                lemma_moved(w, bounds, n + 1, then, here.element(0, name, u), picks, hold);
            }
            lemma_some_of_values(w, x, name, q, here, made, after);
            lemma_present_one(v0);
            assert(!(v0 is Missing) ==> listed(made)[0] == v0);
            assert forall|v: Value| #[trigger] worth(w, run, here, v) implies v == v0 by {
                reveal(gives);
                crate::called::lemma_arguments_give(w, seq![run], xs, here, seq![v]);
                assert(gives(w, xs[0], here, seq![v][0]));
                assert(gives(w, xs[0], here, values[0]));
                assert(alike(here, here));
            }
        },
    }
}

/// A name more is read where what it goes through is.
proof fn lemma_readable_more(bounds: Seq<Bound>, n: int, of: Term, x: means::Term)
    requires
        0 <= n < bounds.len(),
        readable(bounds.take(n)),
        goes_through(bounds[n], of),
        says_term(of.formal(), x),
    ensures
        readable(bounds.take(n + 1)),
{
    let more = bounds.take(n + 1);
    assert forall|k: int| 0 <= k < more.len() implies (#[trigger] more[k] matches Bound::SoFar(run)
        ==> exists|y: means::Term| #[trigger] says_term(run.formal(), y)) by {
        if k < n {
            assert(more[k] == bounds.take(n)[k]);
        } else {
            match more[k] {
                Bound::SoFar(run) => {
                    let xs = x->Call_1;
                    assert(bounds[n] == Bound::SoFar(run));
                    assert(crate::made::terms_say(crate::made::each(seq![run]), xs));
                    assert(crate::made::each(seq![run])->List_0[0] == run.formal());
                    assert(says_term(run.formal(), xs[0]));
                },
                _ => {},
            }
        }
    }
}

/// What `list` keeps of one value.
proof fn lemma_present_one(v: Value)
    ensures
        present(seq![v]) == if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal(Seq::filter);
    let of = seq![v];
    assert(of.drop_last() =~= Seq::<Value>::empty());
    reveal_with_fuel(Seq::filter, 2);
    assert(present(of) =~= if v is Missing {
        Seq::<Value>::empty()
    } else {
        seq![v]
    });
}

/// What the rest answers where the names stand.
proof fn lemma_meets(
    w: World,
    at: Scope,
    bounds: Seq<Bound>,
    k: int,
    meets: Predicate,
    q: means::Predicate,
    picks: Seq<Value>,
    then: Scope,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        answered_from(w, at, bounds, k, meets, hold),
        readable(bounds.take(k)),
        says(meets.formal(), q),
    ensures
        named(w, at, bounds.take(k), picks, then) ==> tells(
            w,
            q,
            then,
            reaches(w, bounds, k, then, picks, hold),
        ),
{
    if named(w, at, bounds.take(k), picks, then) {
        assert(true_when(w, meets, then, reaches(w, bounds, k, then, picks, hold)));
    }
}

/// Reaching from alike scopes is one.
proof fn lemma_moved(
    w: World,
    bounds: Seq<Bound>,
    k: int,
    a: Scope,
    b: Scope,
    picks: Seq<Value>,
    hold: spec_fn(Seq<Value>) -> bool,
)
    requires
        0 <= k,
    ensures
        alike(a, b) ==> reaches(w, bounds, k, a, picks, hold) == reaches(
            w,
            bounds,
            k,
            b,
            picks,
            hold,
        ),
{
    if alike(a, b) {
        if reaches(w, bounds, k, a, picks, hold) {
            lemma_reaches_alike(w, bounds, k, a, b, picks, hold);
        }
        if reaches(w, bounds, k, b, picks, hold) {
            lemma_reaches_alike(w, bounds, k, b, a, picks, hold);
        }
    }
}

/// `some` over a value, for what each element has where there is a value.
proof fn lemma_some_of_values(
    w: World,
    x: means::Term,
    name: Text,
    q: means::Predicate,
    at: Scope,
    v: Value,
    after: spec_fn(Value) -> bool,
)
    requires
        gives(w, x, at, v),
        forall|i: int, here: Scope|
            0 <= i < listed(v).len() && alike(here, at) && !(v is Missing) ==> tells(
                w,
                q,
                #[trigger] here.element(i as nat, name, listed(v)[i]),
                after(listed(v)[i]),
            ),
    ensures
        tells(
            w,
            means::Predicate::Some(x, name, Box::new(q)),
            at,
            !(v is Missing) && exists|i: int|
                0 <= i < listed(v).len() && after(#[trigger] listed(v)[i]),
        ),
{
    if v is Missing {
        reveal(tells);
        reveal(gives);
        let whole = means::Predicate::Some(x, name, Box::new(q));
        assert forall|here: Scope| #[trigger] alike(here, at) implies (pred(
            w,
            whole,
            here,
        ) matches Ok(t) && !(t is True)) by {
            opentide_semantics::spelled::lemma_pred(w, whole, here);
            reveal(opentide_semantics::meaning::over_elements);
            assert(alike(here.part(0), at));
        }
    } else {
        lemma_some_tells(w, x, name, q, at, v, after);
    }
}

} // verus!
