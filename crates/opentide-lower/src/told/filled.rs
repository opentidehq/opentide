//! What a profile's row means once its holes are filled: the row's own
//! expression, evaluated on the values of its arguments (`row_value`, and
//! `row_truth` for a row that is a test).
//!
//! [`crate::fill`] says which JSON a filled row is. What is proved here is that
//! its value depends on nothing but the values of its arguments, for every tidy
//! template (`tidy`): whatever terms fill the holes, as long as none reads an
//! element from outside it, the filled row has the value that the row has for
//! their values (`lemma_row_worth`, `lemma_row_truth`, and `lemma_once_worth` for
//! what [`crate::fill`] writes once). A row whose expression has no meaning by
//! the semantics has no value here either, and nothing is said of it.
//!
//! It holds in every environment that the module admits. What a row's box
//! answers, what an open option picks and how a module's own tokenizers cut a
//! word are the environment's and the module's, so they are parameters of the
//! value. So is the run's time, for `{"run": "now"}`.
//!
//! All of it is ghost code but the check that a template is tidy.

#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Run, RunId, Scope, Site, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form::readers;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::truth::Truth;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Edges;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::fill::{Absent, Given, Hole, filling, has, hole_of, is_element, once, suits};
#[cfg(verus_keep_ghost)]
use crate::form::{Predicate, Term, Value as _};
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::exact::{comes_to, may_be, only};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};

#[cfg(verus_keep_ghost)]
mod alike;
#[cfg(verus_keep_ghost)]
pub mod example;
#[cfg(verus_keep_ghost)]
mod node;
#[cfg(verus_keep_ghost)]
mod once;
#[cfg(verus_keep_ghost)]
mod shape;
pub mod single;
mod tidy;
#[cfg(verus_keep_ghost)]
mod walk;

#[cfg(verus_keep_ghost)]
pub use tidy::{
    Shape, Spot, binds, fits_shape, held_name, inside, item_is_tidy, may_bind, pred_shape, spot_of,
    term_shape, texts, tidy, tidy_at, tidy_test,
};
pub use tidy::{is_tidy, is_tidy_test};
#[cfg(verus_keep_ghost)]
pub use walk::kept;

verus! {

/// The name that stands for the argument with this number: as many NULs as the
/// number and one more. A tidy template binds no name that begins with one.
pub open spec fn reference(i: int) -> Seq<char> {
    Seq::new((i + 1) as nat, |k: int| '\0')
}

/// A reference to the argument with this number, as a module writes it.
pub open spec fn referred(i: int) -> formal::Json {
    formal::Json::Object(seq![("element"@, formal::Json::Str(reference(i)))])
}

/// The references to so many arguments.
pub open spec fn references(n: nat) -> Seq<formal::Json> {
    Seq::new(n, |i: int| referred(i))
}

/// What a hole for one argument is filled with: the value written for it, or
/// `null` where there is none.
pub open spec fn put(hole: Hole, of: Seq<formal::Json>) -> formal::Json {
    match hole {
        Hole::Term(n) if n < of.len() => of[n as int],
        _ => formal::Json::Null,
    }
}

/// [`filling`] for a template whose holes are all `arg` and `args`, over the
/// JSON of the arguments alone.
pub open spec fn filled_with(t: formal::Json, of: Seq<formal::Json>) -> formal::Json
    decreases
            t,
            (if t is List {
                t->List_0.len() + 1
            } else {
                0
            }),
{
    match hole_of(t) {
        Some(hole) if !(hole is Rest) => put(hole, of),
        _ => match t {
            formal::Json::List(items) => formal::Json::List(filled_items(t, items.len(), of)),
            formal::Json::Object(members) => formal::Json::Object(
                Seq::new(
                    members.len(),
                    |i: int|
                        if 0 <= i < members.len() {
                            (members[i].0, filled_with(members[i].1, of))
                        } else {
                            (Seq::empty(), formal::Json::Null)
                        },
                ),
            ),
            _ => t,
        },
    }
}

/// The arguments from one on.
pub open spec fn from_on(of: Seq<formal::Json>, from: int) -> Seq<formal::Json> {
    Seq::new(
        if from < of.len() {
            (of.len() - from) as nat
        } else {
            0
        },
        |i: int| of[from + i],
    )
}

/// The first items of a list with theirs filled.
pub open spec fn filled_items(t: formal::Json, n: nat, of: Seq<formal::Json>) -> Seq<formal::Json>
    decreases t, n,
    when t is List && n <= t->List_0.len()
{
    if n == 0 {
        Seq::empty()
    } else {
        let item = t->List_0[n - 1];
        filled_items(t, (n - 1) as nat, of) + match hole_of(item) {
            Some(Hole::Rest(from)) => from_on(of, from as int),
            _ => seq![filled_with(item, of)],
        }
    }
}

/// A run of a module that is a row alone: nothing but its own tokenizers, the
/// environment and the time.
pub open spec fn row_world(e: Env, own: Map<Text, Text>, now: int) -> World {
    World {
        module: means::Module {
            language: Seq::empty(),
            profile: Seq::empty(),
            plans: Map::empty(),
            once: Set::empty(),
            tokenizers: own,
            context: Seq::empty(),
            bounds: Seq::empty(),
            alert: None,
        },
        env: e,
        run: Run {
            id: RunId::Nth(0),
            now,
            start: None,
            end: None,
            edges: Edges::RightOpen,
            events: Seq::empty(),
            started_by: None,
        },
        left: 0,
    }
}

/// Each reference with the value of its argument.
pub open spec fn named(args: Seq<Value>) -> Map<Text, Value> {
    Map::new(
        Seq::new(args.len(), |i: int| reference(i)).to_set(),
        |name: Text| args[name.len() - 1],
    )
}

/// A scope with an empty row, whose elements are the references.
pub open spec fn row_scope(args: Seq<Value>) -> Scope {
    Scope { elements: named(args), ..Scope::empty(Site { run: RunId::Nth(0), way: Seq::empty() }) }
}

/// The row, filled with a reference for each argument, read as a term. All
/// readings of it have one value ([`lemma_row_worth`]).
pub open spec fn row_term(t: formal::Json, args: nat) -> means::Term {
    choose|x: means::Term| says_term(filled_with(t, references(args)), x)
}

/// A row that is a term, filled with terms, has the shape of a term: it is one as an
/// argument of a box too.
pub proof fn lemma_row_plainly(t: formal::Json, given: Seq<Given>, r: Term)
    requires
        tidy(t),
        get(t, "row"@) is None,
        suits(t, given),
        forall|i: int| 0 <= i < given.len() ==> plainly((#[trigger] given[i]).term.formal()),
        r.formal() == filling(t, given),
    ensures
        plainly(r.formal()),
{
    shape::lemma_filling(t, Spot::Term, Seq::empty(), given);
    if let Some(hole) = hole_of(t) {
        assert(has(t, hole));
    }
    node::lemma_tidy_plainly(t, formals(given));
}

/// A row that is a term and no hole, filled, has the shape of a term whatever it is
/// filled with, and no key that the row has not.
pub proof fn lemma_row_keys(t: formal::Json, given: Seq<Given>, r: Term)
    requires
        tidy(t),
        t is Object,
        hole_of(t) is None,
        get(t, "row"@) is None,
        r.formal() == filling(t, given),
    ensures
        plainly(r.formal()),
        forall|key: Seq<char>| get(t, key) is None ==> #[trigger] get(r.formal(), key) is None,
{
    shape::lemma_filling(t, Spot::Term, Seq::empty(), given);
    node::lemma_tidy_plainly(t, formals(given));
    shape::lemma_filled_object(t, formals(given));
}

/// The same read as a predicate.
pub open spec fn row_pred(t: formal::Json, args: nat) -> means::Predicate {
    choose|p: means::Predicate| says(filled_with(t, references(args)), p)
}

/// What a row's expression gives for these values: the row filled with a name
/// for each argument, asked where each name has its value.
pub open spec fn row_value(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    t: formal::Json,
    args: Seq<Value>,
) -> Value {
    term(row_world(e, own, now), row_term(t, args.len()), row_scope(args))->Ok_0
}

/// The same for a row that is a test.
pub open spec fn row_truth(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    t: formal::Json,
    args: Seq<Value>,
) -> Truth {
    pred(row_world(e, own, now), row_pred(t, args.len()), row_scope(args))->Ok_0
}

/// Whether two scopes differ in their elements and their place alone.
pub open spec fn elsewhere(here: Scope, at: Scope) -> bool {
    here.row == at.row && here.of == at.of && here.params == at.params
}

/// Whether a term of a draft has this value in every scope that differs from
/// this one in its elements alone: it reads no element from outside. A row
/// writes an argument inside a `list_map`, where one more element has a name.
pub open spec fn stays_worth(w: World, x: Term, at: Scope, v: Value) -> bool {
    forall|here: Scope| #[trigger] elsewhere(here, at) ==> worth(w, x, here, v)
}

/// Whether a predicate of a draft comes to this, in the same way.
pub open spec fn stays_truth(w: World, p: Predicate, at: Scope, truth: Truth) -> bool {
    forall|here: Scope| #[trigger] elsewhere(here, at) ==> may_be(w, p, here, only(truth))
}

/// The values that the arguments are written as.
pub open spec fn formals(given: Seq<Given>) -> Seq<formal::Json> {
    Seq::new(given.len(), |i: int| given[i].term.formal())
}

/// A tidy row that is a term, filled with any arguments, has the row's value on
/// their values: in every scope that differs from the arguments' in its
/// elements alone, and whatever the module is besides.
///
/// A language shows that each argument's term has its value (`stays_worth`), and
/// then only says what the row's expression gives on those values
/// (`row_value`).
pub proof fn lemma_row_worth(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Value>,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                args[i],
            ),
        r.formal() == filling(t, given),
    ensures
        stays_worth(w, r, at, row_value(w.env, w.module.tokenizers, w.run.now, t, args)),
{
    let keep = |s: Scope| true;
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(given),
        at,
        keep,
        args,
    };
    assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] given[i]).term.formal())
        && forall|here: Scope| #[trigger]
        walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]) by {
        assert forall|here: Scope| #[trigger] walk::kept(here, at, keep) implies worth(
            w,
            given[i].term,
            here,
            args[i],
        ) by {
            assert(elsewhere(here, at));
        }
    }
    lemma_held(w, given, at, keep, args, h);
    shape::lemma_filling(t, Spot::Term, Seq::empty(), given);
    let v = row_value(w.env, w.module.tokenizers, w.run.now, t, args);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, r, here, v) by {
        assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
            w,
            y,
            here,
            v,
        ) by {
            reveal(says_term);
            let deep = choose|deep: nat| (#[trigger] readers(deep).term)(r.formal()) == Some(y);
            reveal(gives);
            assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies (term(
                w,
                y,
                there,
            ) matches Ok(u) && u == v) by {
                lemma_row_paired(h, there);
                lemma_walked(h, t, deep, there, y);
            }
        }
    }
}

/// A term of a tidy row filled with what the walk holds has the row's value.
proof fn lemma_walked(h: walk::Case, t: formal::Json, deep: nat, there: Scope, y: means::Term)
    requires
        walk::held(h),
        h.row == row_world(h.w.env, h.w.module.tokenizers, h.w.run.now),
        tidy(t),
        walk::paired(h, row_scope(h.args), there, Seq::empty()),
        (readers(deep).term)(filled_with(t, h.of)) == Some(y),
    ensures
        term(h.w, y, there) == Ok::<Value, Stop>(
            row_value(h.w.env, h.w.module.tokenizers, h.w.run.now, t, h.args),
        ),
{
    walk::lemma_term_filled(h, t, deep, row_scope(h.args), there, Seq::empty(), y);
    let named = filled_with(t, references(h.args.len()));
    let some = (readers(deep).term)(named)->0;
    reveal(says_term);
    assert(says_term(named, some));
    let x = row_term(t, h.args.len());
    assert(says_term(named, x));
    let d = choose|d: nat| (#[trigger] readers(d).term)(named) == Some(x);
    assert((readers(d).term)(named) == Some(x));
}

/// What the walk holds for the arguments of a row, in the draft's own scope.
proof fn lemma_row_case(w: World, given: Seq<Given>, at: Scope, args: Seq<Value>) -> (h: walk::Case)
    requires
        admits(w.module, w.env),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                args[i],
            ),
    ensures
        walk::held(h),
        h.of == formals(given),
        h.args == args,
        walk::paired(h, row_scope(args), at, Seq::empty()),
{
    let keep = |s: Scope| true;
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(given),
        at,
        keep,
        args,
    };
    assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] given[i]).term.formal())
        && forall|here: Scope| #[trigger]
        walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]) by {
        assert forall|here: Scope| #[trigger] walk::kept(here, at, keep) implies worth(
            w,
            given[i].term,
            here,
            args[i],
        ) by {
            assert(elsewhere(here, at));
        }
    }
    lemma_held(w, given, at, keep, args, h);
    lemma_row_paired(h, at);
    h
}

/// Where a filled row has a reading, the row of names has one.
proof fn lemma_row_read(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Value>,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                args[i],
            ),
        r.formal() == filling(t, given),
        exists|y: means::Term| #[trigger] says_term(r.formal(), y),
    ensures
        says_term(filled_with(t, references(args.len())), row_term(t, args.len())),
{
    let h = lemma_row_case(w, given, at, args);
    shape::lemma_filling(t, Spot::Term, Seq::empty(), given);
    let y = choose|y: means::Term| #[trigger] says_term(r.formal(), y);
    reveal(says_term);
    let deep = choose|deep: nat| (#[trigger] readers(deep).term)(r.formal()) == Some(y);
    walk::lemma_term_filled(h, t, deep, row_scope(args), at, Seq::empty(), y);
    let named = filled_with(t, references(args.len()));
    let some = (readers(deep).term)(named)->0;
    assert(says_term(named, some));
}

/// The same of a row that is a test.
proof fn lemma_row_truth_read(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Value>,
    p: Predicate,
)
    requires
        admits(w.module, w.env),
        tidy_test(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                args[i],
            ),
        p.formal() == filling(t, given),
        exists|q: means::Predicate| #[trigger] says(p.formal(), q),
    ensures
        says(filled_with(t, references(args.len())), row_pred(t, args.len())),
{
    let h = lemma_row_case(w, given, at, args);
    shape::lemma_filling(t, Spot::Pred, Seq::empty(), given);
    let q = choose|q: means::Predicate| #[trigger] says(p.formal(), q);
    reveal(says);
    let deep = choose|deep: nat| (#[trigger] readers(deep).predicate)(p.formal()) == Some(q);
    walk::lemma_pred_filled(h, t, deep, row_scope(args), at, Seq::empty(), q);
    let named = filled_with(t, references(args.len()));
    let some = (readers(deep).predicate)(named)->0;
    assert(says(named, some));
}

/// The same for a tidy row that is a test.
pub proof fn lemma_row_truth(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    args: Seq<Value>,
    p: Predicate,
)
    requires
        admits(w.module, w.env),
        tidy_test(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && stays_worth(
                w,
                given[i].term,
                at,
                args[i],
            ),
        p.formal() == filling(t, given),
    ensures
        stays_truth(w, p, at, row_truth(w.env, w.module.tokenizers, w.run.now, t, args)),
{
    let keep = |s: Scope| true;
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(given),
        at,
        keep,
        args,
    };
    assert forall|i: int| 0 <= i < args.len() implies plainly((#[trigger] given[i]).term.formal())
        && forall|here: Scope| #[trigger]
        walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]) by {
        assert forall|here: Scope| #[trigger] walk::kept(here, at, keep) implies worth(
            w,
            given[i].term,
            here,
            args[i],
        ) by {
            assert(elsewhere(here, at));
        }
    }
    lemma_held(w, given, at, keep, args, h);
    shape::lemma_filling(t, Spot::Pred, Seq::empty(), given);
    let truth = row_truth(w.env, w.module.tokenizers, w.run.now, t, args);
    let named = filled_with(t, references(args.len()));
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies may_be(
        w,
        p,
        here,
        only(truth),
    ) by {
        assert forall|q: means::Predicate| #[trigger] says(p.formal(), q) implies comes_to(
            w,
            q,
            here,
            only(truth),
        ) by {
            reveal(says);
            let deep = choose|deep: nat|
                (#[trigger] readers(deep).predicate)(p.formal()) == Some(q);
            reveal(comes_to);
            assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies only(
                truth,
            )(pred(w, q, there)) by {
                lemma_row_paired(h, there);
                walk::lemma_pred_filled(h, t, deep, row_scope(args), there, Seq::empty(), q);
                let some = (readers(deep).predicate)(named)->0;
                assert(says(named, some));
                let asked = row_pred(t, args.len());
                assert(says(named, asked));
                let d = choose|d: nat| (#[trigger] readers(d).predicate)(named) == Some(asked);
                assert((readers(d).predicate)(named) == Some(asked));
            }
        }
    }
}

/// What [`lemma_row_worth_kept`] says of a tidy row, of one that is a test.
pub proof fn lemma_row_truth_kept(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    keep: spec_fn(Scope) -> bool,
    args: Seq<Value>,
    p: Predicate,
)
    requires
        admits(w.module, w.env),
        tidy_test(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && forall|
                here: Scope,
            | #[trigger]
                walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]),
        forall|b: Scope, n: nat| keep(b) ==> #[trigger] keep(b.part(n)),
        forall|a: Scope, b: Scope|
            #![trigger keep(a), keep(b)]
            keep(a) && crate::told::alike(a, b) ==> keep(b),
        forall|b: Scope, name: Text, i: nat, v: Value|
            keep(b) && may_bind(name) ==> #[trigger] keep(b.element(i, name, v)),
        p.formal() == filling(t, given),
    ensures
        forall|here: Scope| #[trigger]
            walk::kept(here, at, keep) ==> may_be(
                w,
                p,
                here,
                only(row_truth(w.env, w.module.tokenizers, w.run.now, t, args)),
            ),
{
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(given),
        at,
        keep,
        args,
    };
    lemma_held(w, given, at, keep, args, h);
    shape::lemma_filling(t, Spot::Pred, Seq::empty(), given);
    let truth = row_truth(w.env, w.module.tokenizers, w.run.now, t, args);
    let named = filled_with(t, references(args.len()));
    assert forall|here: Scope| #[trigger] walk::kept(here, at, keep) implies may_be(
        w,
        p,
        here,
        only(truth),
    ) by {
        assert forall|q: means::Predicate| #[trigger] says(p.formal(), q) implies comes_to(
            w,
            q,
            here,
            only(truth),
        ) by {
            reveal(says);
            let deep = choose|deep: nat|
                (#[trigger] readers(deep).predicate)(p.formal()) == Some(q);
            reveal(comes_to);
            assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies only(
                truth,
            )(pred(w, q, there)) by {
                assert(keep(there));
                lemma_row_paired(h, there);
                walk::lemma_pred_filled(h, t, deep, row_scope(args), there, Seq::empty(), q);
                let some = (readers(deep).predicate)(named)->0;
                assert(says(named, some));
                let asked = row_pred(t, args.len());
                assert(says(named, asked));
                let d = choose|d: nat| (#[trigger] readers(d).predicate)(named) == Some(asked);
                assert((readers(d).predicate)(named) == Some(asked));
            }
        }
    }
}

/// What the arguments of a row are to the walk, in the scopes that `keep` leaves.
proof fn lemma_held(
    w: World,
    given: Seq<Given>,
    at: Scope,
    keep: spec_fn(Scope) -> bool,
    args: Seq<Value>,
    h: walk::Case,
)
    requires
        admits(w.module, w.env),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && forall|
                here: Scope,
            | #[trigger]
                walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]),
        forall|b: Scope, n: nat| keep(b) ==> #[trigger] keep(b.part(n)),
        forall|a: Scope, b: Scope|
            #![trigger keep(a), keep(b)]
            keep(a) && crate::told::alike(a, b) ==> keep(b),
        forall|b: Scope, name: Text, i: nat, v: Value|
            keep(b) && may_bind(name) ==> #[trigger] keep(b.element(i, name, v)),
        h == (walk::Case {
            w,
            row: row_world(w.env, w.module.tokenizers, w.run.now),
            of: formals(given),
            at,
            keep,
            args,
        }),
    ensures
        walk::held(h),
{
    assert forall|i: int| 0 <= i < h.of.len() implies plainly(#[trigger] h.of[i]) && walk::answers(
        w,
        h.of[i],
        at,
        h.keep,
        args[i],
    ) by {
        let x_of = given[i].term;
        assert(h.of[i] == x_of.formal());
        assert forall|deep: nat| (#[trigger] (readers(deep).term)(h.of[i])) is Some implies forall|
            here: Scope,
        | #[trigger]
            walk::kept(here, at, h.keep) ==> term(w, (readers(deep).term)(h.of[i])->0, here)
                == Ok::<Value, Stop>(args[i]) by {
            reveal(says_term);
            let x = (readers(deep).term)(h.of[i])->0;
            assert(says_term(x_of.formal(), x));
            assert forall|here: Scope| #[trigger] walk::kept(here, at, h.keep) implies term(
                w,
                x,
                here,
            ) == Ok::<Value, Stop>(args[i]) by {
                assert(worth(w, x_of, here, args[i]));
                reveal(gives);
                assert(crate::told::alike(here, here));
            }
        }
    }
}

/// What a tidy row is, where the arguments have their values in the scopes that
/// `keep` leaves, and not in all that differ in elements: in those, whatever the
/// module is besides. `keep` is left by a scope that is alike, one that is moved
/// to a part, and one that has an element added that a row may bind.
pub proof fn lemma_row_worth_kept(
    w: World,
    t: formal::Json,
    given: Seq<Given>,
    at: Scope,
    keep: spec_fn(Scope) -> bool,
    args: Seq<Value>,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        given.len() == args.len(),
        forall|i: int|
            0 <= i < args.len() ==> plainly((#[trigger] given[i]).term.formal()) && forall|
                here: Scope,
            | #[trigger]
                walk::kept(here, at, keep) ==> worth(w, given[i].term, here, args[i]),
        forall|b: Scope, n: nat| keep(b) ==> #[trigger] keep(b.part(n)),
        forall|a: Scope, b: Scope|
            #![trigger keep(a), keep(b)]
            keep(a) && crate::told::alike(a, b) ==> keep(b),
        forall|b: Scope, name: Text, i: nat, v: Value|
            keep(b) && may_bind(name) ==> #[trigger] keep(b.element(i, name, v)),
        r.formal() == filling(t, given),
    ensures
        forall|here: Scope| #[trigger]
            walk::kept(here, at, keep) ==> worth(
                w,
                r,
                here,
                row_value(w.env, w.module.tokenizers, w.run.now, t, args),
            ),
{
    let h = walk::Case {
        w,
        row: row_world(w.env, w.module.tokenizers, w.run.now),
        of: formals(given),
        at,
        keep,
        args,
    };
    lemma_held(w, given, at, keep, args, h);
    shape::lemma_filling(t, Spot::Term, Seq::empty(), given);
    let v = row_value(w.env, w.module.tokenizers, w.run.now, t, args);
    assert forall|here: Scope| #[trigger] walk::kept(here, at, keep) implies worth(
        w,
        r,
        here,
        v,
    ) by {
        assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
            w,
            y,
            here,
            v,
        ) by {
            reveal(says_term);
            let deep = choose|deep: nat| (#[trigger] readers(deep).term)(r.formal()) == Some(y);
            reveal(gives);
            assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies (term(
                w,
                y,
                there,
            ) matches Ok(u) && u == v) by {
                assert(keep(there));
                lemma_row_paired(h, there);
                lemma_walked(h, t, deep, there, y);
            }
        }
    }
}

/// Each name has its argument's value in the row's scope.
proof fn lemma_row_named(args: Seq<Value>)
    ensures
        forall|i: int|
            0 <= i < args.len() ==> row_scope(args).elements.contains_key(#[trigger] reference(i))
                && row_scope(args).elements[reference(i)] == args[i],
{
    let names = Seq::new(args.len(), |i: int| reference(i));
    assert forall|i: int| 0 <= i < args.len() implies row_scope(args).elements.contains_key(
        #[trigger] reference(i),
    ) && row_scope(args).elements[reference(i)] == args[i] by {
        assert(names[i] == reference(i));
        assert(names.contains(reference(i)));
    }
}

/// The scope that names the arguments, beside any that differs from the draft's
/// in its elements alone.
proof fn lemma_row_paired(h: walk::Case, b: Scope)
    requires
        walk::kept(b, h.at, h.keep),
    ensures
        walk::paired(h, row_scope(h.args), b, Seq::empty()),
{
    lemma_row_named(h.args);
}

/// What a row of one argument gives where it is written once ([`once`]).
pub open spec fn once_value(
    e: Env,
    own: Map<Text, Text>,
    now: int,
    t: formal::Json,
    v: Value,
    absent: Absent,
) -> Value {
    let found = if v is Missing {
        Value::Missing
    } else {
        row_value(e, own, now, t, seq![v])
    };
    match absent {
        Absent::Missing => found,
        Absent::Empty => if found is Missing {
            Value::Str(Seq::empty())
        } else {
            found
        },
    }
}

/// A tidy row whose one argument is written once has the row's value on the
/// argument's, and what `absent` says without one.
pub proof fn lemma_once_worth(
    w: World,
    t: formal::Json,
    element: Given,
    argument: Term,
    at: Scope,
    v: Value,
    absent: Absent,
    r: Term,
)
    requires
        admits(w.module, w.env),
        tidy(t),
        is_element(element),
        plainly(argument.formal()),
        stays_worth(w, argument, at, v),
        r.formal() == once(t, element, argument.formal(), absent),
    ensures
        stays_worth(w, r, at, once_value(w.env, w.module.tokenizers, w.run.now, t, v, absent)),
{
    let value = once_value(w.env, w.module.tokenizers, w.run.now, t, v, absent);
    assert forall|here: Scope| #[trigger] elsewhere(here, at) implies worth(w, r, here, value) by {
        assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(
            w,
            y,
            here,
            value,
        ) by {
            reveal(says_term);
            let deep = choose|deep: nat| (#[trigger] readers(deep).term)(r.formal()) == Some(y);
            reveal(gives);
            assert forall|there: Scope| #[trigger] crate::told::alike(there, here) implies (term(
                w,
                y,
                there,
            ) matches Ok(u) && u == value) by {
                once::lemma_once_value(w, t, element, argument, at, v, absent, deep, y, there);
            }
        }
    }
}

} // verus!
