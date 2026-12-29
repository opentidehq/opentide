//! The frame of the walk and the stages: what a lowering at work is read as, and what each
//! step of it promises (#5243).
//!
//! The walk (`scalar`, `calling`) and the stages (`tabular/*`) call each other, so none of
//! them is proved alone. Each step has a contract here, written before its body is proved: a
//! body that is not yet proved is a `TEMPORARY(kql-whole)` `external_body` with that contract,
//! and the whole query's theorem (`Kql::lower`) rests on the contracts alone.
//!
//! What a contract says is in terms of `meaning`, which reads the query's tree and never the
//! lowering. [`agrees`] says what is true of a lowering at work, for a meaning asked of the
//! same things. [`lemma_agrees_met`] shows that nothing makes it impossible.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Table as Tuples, Tuple};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

use super::meaning::values::{asks, converted};
use super::meaning::{self, Asked, Bound, Tabled, outside, type_of};
use super::scalar::{Expressed, Row};
use super::tree::{Call, Expr, Of, Primary, Says, Tabular};
use super::types::{Columns, Table, Type};
use super::{Held, Kql, Made};
use crate::form::{Plan, Predicate, Term, Value as _};
use crate::made::{says_plan, says_term};
use crate::session::refers;
use crate::told::exact::may_be;
use crate::told::outcomes::{Comes, comes, worth_any};
use crate::told::rows::within;

verus! {

// ------------------------------------------------------------------ rows
/// The columns of a row or a table, as a meaning names them.
pub(in crate::kql) open spec fn known(columns: Seq<(String, Type)>) -> Seq<(Text, Type)> {
    columns.map_values(|c: (String, Type)| (c.0@, c.1))
}

/// The rows of a table, as a meaning gives them.
pub(in crate::kql) open spec fn rows_in(t: Fate<Tuples>) -> Fate<Seq<Record>> {
    match t {
        Err(stop) => Err(stop),
        Ok(rows) => Ok(rows.map_values(|r: Tuple| r.row)),
    }
}

/// Whether a plan as written gives rows of which a meaning allows these, wherever in the
/// module it stands and whatever row its place has.
pub(in crate::kql) open spec fn gives_json(
    w: World,
    p: formal::Json,
    at: Scope,
    may: spec_fn(Fate<Seq<Record>>) -> bool,
) -> bool {
    forall|x: means::Plan| #[trigger]
        says_plan(p, x) ==> forall|here: Scope| #[trigger]
            within(here, at) ==> may(rows_in(table(w, x, here)))
}

/// The same of a draft's plan.
pub(in crate::kql) open spec fn gives_rows(
    w: World,
    p: Plan,
    at: Scope,
    may: spec_fn(Fate<Seq<Record>>) -> bool,
) -> bool {
    gives_json(w, p.formal(), at, may)
}

/// Whether a table is the one a meaning says: its plan gives rows that it allows, and it has
/// its columns.
pub(in crate::kql) open spec fn says_table(
    r: Table,
    w: World,
    at: Scope,
    said: Tabled,
) -> bool {
    &&& gives_rows(w, r.plan, at, said.may)
    &&& known(r.columns@) == said.columns
    &&& r.open == said.open
}

// ------------------------------------------------------------------ the world
/// Whether a module has these plans under their names.
pub(in crate::kql) open spec fn has_named(
    m: means::Module,
    named: Seq<(Text, formal::Json)>,
) -> bool {
    forall|i: int|
        0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
            named[i].1,
            m.plans[named[i].0],
        )
}

/// Whether a world is one that the plans a lowering has made so far are read in: the module
/// has them, a run of it has a step left for each, and what is evaluated once is so.
pub(in crate::kql) open spec fn runs_in(k: Kql, w: World) -> bool {
    &&& admits(w.module, w.env)
    &&& has_named(w.module, k.s.named())
    &&& k.s.alone().to_set().subset_of(w.module.once)
    &&& w.left >= k.s.named().len()
}

/// Whether a row has nothing but its columns: no side of a join, no window, no aggregate, no
/// `search`. What these add to what an expression means is the stages' to say.
pub(in crate::kql) open spec fn is_plain(row: Row) -> bool {
    &&& row.side is None
    &&& row.windows is None
    &&& row.aggregates is None
    &&& row.search is None
}

// ------------------------------------------------------------------ agreeing
/// Whether what a lowering holds for the number of a parameter, or of rows an `as` names, is
/// what a meaning asked of the same says of it: a value is worth the outcomes of the
/// parameter, and rows are given by a plan that gives the table.
pub(in crate::kql) open spec fn held_agrees(
    n: usize,
    held: Held,
    q: Asked,
    w: World,
    at: Scope,
) -> bool {
    &&& q.given.dom().contains(n as nat)
    &&& match held {
        Held::Value(t, ty) => q.given[n as nat] matches Bound::Value(c, said) && said == ty
            && worth_any(w, t, at, c),
        Held::Rows(plan, columns, open) => q.given[n as nat] matches Bound::Table(said)
            && said.columns == known(columns@) && said.open == open && gives_rows(
            w,
            plan,
            at,
            said.may,
        ),
    }
}

/// Whether the plan that a lowering made for a `let` of a table, which it keeps by where the
/// `let` is written, gives what a meaning says of that table.
pub(in crate::kql) open spec fn made_agrees(
    n: usize,
    m: Made,
    q: Asked,
    w: World,
    at: Scope,
) -> bool {
    forall|l: super::tree::Let| #[trigger]
        l.at.start == n ==> match l.of {
            Of::Table(t) => {
                let said = (q.tables)(t);
                &&& known(m.columns@) == said.columns
                &&& m.open == said.open
                &&& forall|j: formal::Json| #[trigger]
                    refers(j, m.plan@) ==> gives_json(w, j, at, said.may)
            },
            _ => true,
        }
}

/// Whether a meaning asked of the row `columns` is asked what a lowering at work has made:
/// the profile's rows and the tokenizers it has, the row's columns, and each name it holds.
/// Nothing is said of what the environment's boxes answer: a box is told its answer by the
/// environment, whatever the query.
pub(in crate::kql) open spec fn agrees_in(
    k: Kql,
    columns: Seq<(Text, Type)>,
    open: bool,
    q: Asked,
    w: World,
    at: Scope,
) -> bool {
    &&& q.rows == k.s.rows()
    &&& q.own == k.s.cuts()
    &&& q.columns == columns
    &&& q.open == open
    &&& q.stored == Map::<Text, Text>::empty()
    &&& forall|i: int, j: int| 0 <= i < j < k.given@.len() ==> k.given@[i].0 != k.given@[j].0
    &&& forall|i: int|
        0 <= i < k.given@.len() ==> held_agrees(
            (#[trigger] k.given@[i]).0,
            k.given@[i].1,
            q,
            w,
            at,
        )
    &&& forall|i: int, j: int| 0 <= i < j < k.made@.len() ==> k.made@[i].0 != k.made@[j].0
    &&& forall|i: int|
        0 <= i < k.made@.len() ==> made_agrees(
            (#[trigger] k.made@[i]).0,
            k.made@[i].1,
            q,
            w,
            at,
        )
}

/// Whether a meaning asked of a row is asked what a lowering at work has made.
pub(in crate::kql) open spec fn agrees(k: Kql, row: Row, q: Asked, w: World, at: Scope) -> bool {
    agrees_in(k, known(row.columns@), row.open, q, w, at)
}

/// The same where there is no row: a table, whose rows no row of an outer table reaches.
pub(in crate::kql) open spec fn agrees_outside(
    k: Kql,
    q: Asked,
    w: World,
    at: Scope,
) -> bool {
    &&& agrees_in(k, Seq::empty(), false, q, w, at)
    &&& q.row == Seq::<(Text, opentide_semantics::value::Value)>::empty()
}

/// Whether a table is asked as the world and the place of a query give it, whatever row the
/// place has.
pub(in crate::kql) open spec fn asks_outside(q: Asked, w: World, at: Scope) -> bool {
    &&& w.env == q.env
    &&& w.module.tokenizers == q.own
    &&& w.run.now == q.now
    &&& at.of == Map::empty()
    &&& at.params == Map::empty()
    &&& at.elements == Map::empty()
}

/// Whether whatever agreed before a step agrees after it: the lowering at work keeps its
/// frame, in each world that reads what it has made.
pub(in crate::kql) open spec fn keeps_agreeing(before: Kql, row0: Row, after: Kql, row1: Row) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger agrees(before, row0, q, w, at)]
        runs_in(after, w) && agrees(before, row0, q, w, at) ==> agrees(after, row1, q, w, at)
}

/// The same for steps that read no row.
pub(in crate::kql) open spec fn keeps_agreeing_outside(before: Kql, after: Kql) -> bool {
    forall|q: Asked, w: World, at: Scope|
        #![trigger agrees_outside(before, q, w, at)]
        runs_in(after, w) && agrees_outside(before, q, w, at) ==> agrees_outside(after, q, w, at)
}

// ------------------------------------------------------------------ what a step promises
/// Whether an expression made is what `meaning` says of `of`: a value is worth its outcomes
/// and has its type, a test may be what its truth values are.
pub(in crate::kql) open spec fn says_expressed(
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
    of: Expr,
) -> bool {
    match r {
        Expressed::Value(t, ty) => worth_any(w, t, at, meaning::value(q, of)) && ty == type_of(
            q,
            of,
        ),
        Expressed::Test(p) => may_be(w, p, at, meaning::test(q, of)),
    }
}

/// What a step that makes an expression of `of` from a row promises. It holds only where the
/// lowering made no box for the size of what it was given (`Session::too_large`), which no
/// meaning can name; the whole query's theorem says there is none.
pub(in crate::kql) open spec fn walks_expr(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Expressed,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& forall|q: Asked, w: World, at: Scope|
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                ==> says_expressed(r, q, w, at, of)
    }
}

/// The same for a step that gives a term and its type.
pub(in crate::kql) open spec fn walks_term(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: (Term, Type),
) -> bool {
    walks_expr(before, row0, after, row1, of, Expressed::Value(r.0, r.1))
}

/// The same for a step that gives a predicate.
pub(in crate::kql) open spec fn walks_test(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Predicate,
) -> bool {
    walks_expr(before, row0, after, row1, of, Expressed::Test(r))
}

/// The same for a step that gives a term of a type, which what it reads is converted to.
pub(in crate::kql) open spec fn walks_typed(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    to: Type,
    r: Term,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& forall|q: Asked, w: World, at: Scope|
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                ==> worth_any(
                w,
                r,
                at,
                converted(q, meaning::value(q, of), type_of(q, of), to),
            )
    }
}

/// The expression that a pipeline with no stage reads as: a name, a call or a value.
pub(in crate::kql) open spec fn as_value(t: Tabular) -> Option<Expr>
    decreases t,
{
    if t.stages@.len() > 0 {
        None
    } else {
        match t.source.is {
            Primary::Named(n) => Some(Expr { at: n.at, outer: n.at, says: Says::Name(n) }),
            Primary::Call(e) => Some(*e),
            Primary::Value(e) => Some(e),
            Primary::Of(inner) => as_value(inner),
            _ => None,
        }
    }
}

/// What a step that reads a pipeline as a value promises, where it does.
pub(in crate::kql) open spec fn walks_value_of(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Tabular,
    r: Option<(Term, Type)>,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& r matches Some((t, ty)) ==> as_value(of) is Some && forall|
            q: Asked,
            w: World,
            at: Scope,
        |
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                ==> worth_any(w, t, at, meaning::value(q, as_value(of)->0)) && ty == type_of(
                q,
                as_value(of)->0,
            )
    }
}

/// What a step that makes the value of a call promises: of every expression that is the call.
pub(in crate::kql) open spec fn walks_call(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Call,
    r: Expressed,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& forall|q: Asked, w: World, at: Scope, e: Expr|
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at), meaning::call(q, e)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                && e.says == Says::Call(of) ==> match r {
                Expressed::Value(t, ty) => worth_any(w, t, at, meaning::call(q, e)) && ty
                    == type_of(q, e),
                Expressed::Test(p) => may_be(
                    w,
                    p,
                    at,
                    as_test(meaning::call(q, e)),
                ),
            }
    }
}

/// What a call as a test comes to: its value read as a `bool`.
pub(in crate::kql) open spec fn as_test(may: Comes) -> crate::told::exact::May {
    crate::told::outcomes::told_truth(may)
}

/// What a step that expands the function a call stands for promises: it is a step of the same
/// kind as the call, over what is written in the call.
pub(in crate::kql) open spec fn walks_function(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    args: Seq<super::tree::Argument>,
    stands: super::tree::Stands,
    r: Expressed,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& forall|q: Asked, w: World, at: Scope, e: Expr|
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at), meaning::call(q, e)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                && (e.says matches Says::Call(c) && c.args@ == args && c.stands == stands)
                ==> match r {
                Expressed::Value(t, ty) => worth_any(w, t, at, meaning::call(q, e)) && ty
                    == type_of(q, e),
                Expressed::Test(p) => may_be(
                    w,
                    p,
                    at,
                    as_test(meaning::call(q, e)),
                ),
            }
    }
}

/// What a step that makes the value of `toscalar(…)` promises.
pub(in crate::kql) open spec fn walks_scalar(
    before: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    body: Tabular,
    r: Expressed,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing(before, row0, after, row1)
        &&& is_plain(row0) ==> row1 == row0
        &&& forall|q: Asked, w: World, at: Scope, e: Expr|
            #![trigger agrees(after, row1, q, w, at), asks(q, w, at), meaning::value(q, e)]
            is_plain(row0) && runs_in(after, w) && agrees(after, row1, q, w, at) && asks(q, w, at)
                && (e.says matches Says::Scalar(b) && *b == body) ==> says_expressed(r, q, w, at, e)
    }
}

/// What a step that makes the table of a pipeline promises: its plan gives rows that the
/// tables' meaning allows, with the columns and the openness it says.
pub(in crate::kql) open spec fn walks_tabular(
    before: Kql,
    after: Kql,
    of: Tabular,
    r: Table,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing_outside(before, after)
        &&& forall|q: Asked, w: World, at: Scope|
            #![trigger agrees_outside(after, q, w, at), asks_outside(q, w, at)]
            runs_in(after, w) && agrees_outside(after, q, w, at) && asks_outside(q, w, at)
                ==> says_table(r, w, at, (q.tables)(of))
    }
}

/// What the stages after a table promise: given the table that a pipeline's source says, the
/// table of the whole pipeline.
pub(in crate::kql) open spec fn walks_stages(
    before: Kql,
    after: Kql,
    of: Seq<super::tree::Stage>,
    start: Table,
    r: Table,
) -> bool {
    after.s.large() == before.s.large() ==> {
        &&& keeps_agreeing_outside(before, after)
        &&& forall|q: Asked, w: World, at: Scope, whole: Tabular, source: Tabular|
            #![trigger agrees_outside(after, q, w, at), asks_outside(q, w, at), (q.tables)(whole), (q.tables)(source)]
            runs_in(after, w) && agrees_outside(after, q, w, at) && asks_outside(q, w, at)
                && whole.stages@ == of && source.source == whole.source && source.stages@.len() == 0
                && says_table(start, w, at, (q.tables)(source)) ==> says_table(
                r,
                w,
                at,
                (q.tables)(whole),
            )
    }
}

// ------------------------------------------------------------------ non-vacuity
/// What a name that a lowering holds stands for, as a meaning asked of it may take it: the
/// outcomes of a value are any, and the rows of a table are any.
pub(in crate::kql) open spec fn bound_of(held: Held) -> Bound {
    match held {
        Held::Value(_, ty) => Bound::Value(|f: Fate<opentide_semantics::value::Value>| true, ty),
        Held::Rows(_, columns, open) => Bound::Table(
            Tabled {
                columns: known(columns@),
                open,
                stored: Map::empty(),
                may: |f: Fate<Seq<Record>>| true,
            },
        ),
    }
}

/// A meaning is asked of every lowering at work, in every world that reads it, so that what
/// the steps promise is not promised of nothing: some `Asked` agrees, where the lowering
/// holds no table of a `let` (a `let`'s table is one meaning, which only a lowering that made
/// the right plan agrees with, and which each step has to keep agreeing).
pub(in crate::kql) proof fn lemma_agrees_met(k: Kql, row: Row, w: World, at: Scope)
    requires
        w.module.tokenizers == k.s.cuts(),
        at.of == Map::empty(),
        at.params == Map::empty(),
        at.elements == Map::empty(),
        forall|i: int, j: int| 0 <= i < j < k.given@.len() ==> k.given@[i].0 != k.given@[j].0,
        k.made@.len() == 0,
    ensures
        exists|q: Asked| agrees(k, row, q, w, at) && asks(q, w, at),
{
    let entry = |n: nat| choose|i: int|
        0 <= i < k.given@.len() && (#[trigger] k.given@[i]).0 as nat == n;
    assert forall|i: int, j: int| 0 <= i < j < k.given@.len() implies k.given@[i].0 as nat
        != k.given@[j].0 as nat by {}
    let numbers = k.given@.map_values(|e: (usize, Held)| e.0 as nat);
    let given = Map::new(
        numbers.to_set(),
        |n: nat| bound_of(k.given@[entry(n)].1),
    );
    let q = Asked {
        env: w.env,
        rows: k.s.rows(),
        own: k.s.cuts(),
        now: w.run.now,
        row: at.row,
        columns: known(row.columns@),
        open: row.open,
        stored: Map::empty(),
        given,
        tables: |t: Tabular|
            Tabled {
                columns: Seq::empty(),
                open: false,
                stored: Map::empty(),
                may: |f: Fate<Seq<Record>>| true,
            },
    };
    assert(at == (Scope { row: q.row, of: Map::empty(), params: Map::empty(), elements: Map::empty(), site: at.site }));
    assert(asks(q, w, at));
    assert forall|i: int| 0 <= i < k.given@.len() implies held_agrees(
        (#[trigger] k.given@[i]).0,
        k.given@[i].1,
        q,
        w,
        at,
    ) by {
        let n = k.given@[i].0 as nat;
        assert(numbers[i] == n);
        assert(numbers.contains(n));
        assert(given.dom().contains(n));
        assert(entry(n) == i);
        assert(given[n] == bound_of(k.given@[i].1));
        match k.given@[i].1 {
            Held::Value(t, ty) => {
                let c = |f: Fate<opentide_semantics::value::Value>| true;
                assert forall|x: means::Term| #[trigger] says_term(t.formal(), x) implies comes(
                    w,
                    x,
                    at,
                    c,
                ) by {
                    reveal(comes);
                }
            },
            Held::Rows(..) => {},
        }
    }
    assert(agrees(k, row, q, w, at));
}

} // verus!
