//! What `toscalar` of a table gives (#5243): the first column of some row of its plan, as
//! [`values::scalar_of`](super::meaning::values::scalar_of) says.
//!
//! The term picks any row, so the table's rows have to be in any order. Without rows the term
//! has no value, also of a `string`: [`scalar_fit`] says what the term alone gives, and what
//! is around it makes that `""` ([`lemma_scalar_made`]).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Tuple, as_map, is_order, picked, shuffled};
use opentide_semantics::json as formal;
use opentide_semantics::keys;
use opentide_semantics::meaning::{World, sets, table, term};
use opentide_semantics::module as means_as;
use opentide_semantics::test::compared_with;
use opentide_semantics::value::{Record, Text, Value, column, one, over};
use opentide_semantics::words::Elements;
use vstd::prelude::*;

use super::Kql;
use super::compared::no_list;
use super::frame::{
    asked, covered, extends, given_always, given_everywhere, given_holds, gives_texts, goes_on,
    goes_with, holds_texts, is_part, is_rows, keeps_hand, known, means, no_stop, plans_said,
    plans_there, ready, walks, walks_term,
};
use super::meaning::tables::rows::{any_order, in_order_of};
use super::meaning::tables::shapes::shape;
use super::meaning::tables::{tabled, unbound};
use super::meaning::texts::{among, column_members};
use super::meaning::values::{anything, asks, held_as, mapped, scalar_of};
use super::meaning::{self, Asked, Tabled, constant, found, kept_as, loose, outside, type_of};
use super::own::constant_in;
use super::rows::no_constant;
use super::scalar::{Expressed, Row};
use super::sorted::sorts;
use super::sourced::{
    at_hand, covers_tabular, gives_no_value, hand, knows, lemma_at_hand, lemma_hand_back,
    lemma_hand_kept, lemma_knows_at_hand, lemma_one_more_named, lemma_staged, makes, piped,
    reads_well, remembers, sound, walks_body, walks_tabular,
};
use super::staged::{
    all_apart, all_fit, bare, bare_rows, fits_row, gives, gives_so, lemma_gives, lemma_named_plan,
    moves_on, runs, sees,
};
use super::texts::mapped_text;
use super::tree::{Expr, Says, Set, Tabular};
use super::types::{Table, Type};
use crate::esql::value::doubled;
use crate::form::{Predicate, Term, Value as _};
use crate::made::{plainly, says_plan, says_some, says_term};
use crate::profile::RowsSay;
use crate::session::{is_named, refers};

use crate::told::alike;
use crate::told::applied::lemma_column_there;
use crate::told::exact::may_be;
use crate::told::outcomes::{Comes, comes, just, lemma_wider_worth, worth_any};

verus! {

/// What the term of a scalar gives on its own: [`scalar_of`] of rows that have their texts,
/// but no value without rows, whatever the type.
pub(in crate::kql) open spec fn scalar_fit(q: Asked, t: Tabled) -> Comes {
    if t.columns.len() == 0 {
        anything()
    } else {
        |f: Fate<Value>|
            exists|rows: Fate<Seq<Record>>| #[trigger]
                (t.may)(rows) && match rows {
                    Err(stop) => f == Err::<Value, Stop>(stop),
                    Ok(rows) => all_fit(q, t, rows) && if rows.len() > 0 {
                        held_as(
                            column(Value::Map(rows[0]), kept_as(t.stored, t.columns[0].0)),
                            t.columns[0].1,
                        )(f)
                    } else {
                        f == Ok::<Value, Stop>(Value::Missing)
                    },
                }
    }
}

/// Of a type that is no `string`, that is what the scalar gives.
pub(in crate::kql) proof fn lemma_scalar_fit_plain(q: Asked, t: Tabled, f: Fate<Value>)
    requires
        t.columns.len() > 0,
        t.columns[0].1 != Type::Str,
        scalar_fit(q, t)(f),
    ensures
        scalar_of(t)(f),
{
    let rows = choose|rows: Fate<Seq<Record>>| #[trigger]
        (t.may)(rows) && match rows {
            Err(stop) => f == Err::<Value, Stop>(stop),
            Ok(rows) => all_fit(q, t, rows) && if rows.len() > 0 {
                held_as(
                    column(Value::Map(rows[0]), kept_as(t.stored, t.columns[0].0)),
                    t.columns[0].1,
                )(f)
            } else {
                f == Ok::<Value, Stop>(Value::Missing)
            },
        };
    assert((t.may)(rows));
}

/// Of a `string`, with `""` where there is no value, it is too.
pub(in crate::kql) proof fn lemma_scalar_fit_text(q: Asked, t: Tabled, name: Text, f: Fate<Value>)
    requires
        t.columns.len() > 0,
        t.columns[0] == (name, Type::Str),
        q.names.contains(name),
        mapped_text(scalar_fit(q, t))(f),
    ensures
        scalar_of(t)(f),
{
    let may = scalar_fit(q, t);
    let make = |v: Value|
        if v is Missing {
            Value::Str(Seq::empty())
        } else {
            v
        };
    assert(mapped(may, make)(f));
    let g = choose|g: Fate<Value>| #[trigger]
        may(g) && match g {
            Ok(v) => just(make(v))(f),
            Err(stop) => f == Err::<Value, Stop>(stop),
        };
    let rows = choose|rows: Fate<Seq<Record>>| #[trigger]
        (t.may)(rows) && match rows {
            Err(stop) => g == Err::<Value, Stop>(stop),
            Ok(rows) => all_fit(q, t, rows) && if rows.len() > 0 {
                held_as(
                    column(Value::Map(rows[0]), kept_as(t.stored, t.columns[0].0)),
                    t.columns[0].1,
                )(g)
            } else {
                g == Ok::<Value, Stop>(Value::Missing)
            },
        };
    if let Ok(rows) = rows {
        if rows.len() > 0 {
            assert(fits_row(q, t, rows[0]));
            assert(found(t.columns, name) == Some(Type::Str));
            lemma_column_there(rows[0], kept_as(t.stored, name));
        }
    }
    assert((t.may)(rows));
}

/// The column of the first of the rows in the picked order is an outcome of the term.
proof fn lemma_scalar_row(
    q: Asked,
    w: World,
    site: opentide_semantics::env::Site,
    rows: Seq<Tuple>,
    t: Tabled,
    name: Text,
    ty: Type,
)
    requires
        rows.len() > 0,
        (t.may)(Ok(bare_rows(rows))),
        all_fit(q, t, bare_rows(rows)),
        any_order(t),
        t.columns.len() > 0,
        t.columns[0] == (name, ty),
        !loose(ty),
        kept_as(t.stored, name) == name,
    ensures
        scalar_fit(q, t)(Ok(one(column(Value::Map(shuffled(w.env, site, rows)[0].row), name)))),
{
    let plain = bare_rows(rows);
    let order = picked(w.env, site, rows.len());
    assert(is_order(order, rows.len()));
    let turned = in_order_of(plain, order);
    assert((t.may)(Ok(turned)));
    assert(turned.len() == rows.len());
    assert forall|i: int| 0 <= i < turned.len() implies fits_row(q, t, #[trigger] turned[i]) by {
        assert(turned[i] == plain[order[i]]);
    }
    assert(turned[0] == shuffled(w.env, site, rows)[0].row);
}

/// What the term gives where it stands.
proof fn lemma_scalar_at(
    w: World,
    plan: formal::Json,
    named: Seq<(Text, formal::Json)>,
    x: means_as::Term,
    here: Scope,
    q: Asked,
    t: Tabled,
    name: Text,
    ty: Type,
)
    requires
        gives(plan, named, q, t),
        t.beside is None,
        runs(q, w, named),
        bare(here),
        any_order(t),
        t.columns.len() > 0,
        t.columns[0] == (name, ty),
        !loose(ty),
        kept_as(t.stored, name) == name,
        x matches means_as::Term::Scalar(p, c, params) && says_plan(plan, *p) && c == name
            && params.len() == 0,
    ensures
        scalar_fit(q, t)(term(w, x, here)),
{
    reveal(term);
    reveal(sets);
    if let means_as::Term::Scalar(p, c, params) = x {
        let none = Record::empty();
        assert(keys::set(Seq::empty(), sets(w, params), here.part(0)) =~= Ok::<Record, Stop>(none))
            by {
            assert(sets(w, params).len() == 0);
            assert(over(Record::empty(), Seq::empty()) == Record::empty());
        }
        let sc = Scope { row: Seq::empty(), ..here.part(1).given(none) };
        assert(bare(sc));
        lemma_gives(plan, named, q, t, w, *p, sc);
        match table(w, *p, sc) {
            Ok(rows) => {
                if rows.len() > 0 {
                    lemma_scalar_row(
                        q,
                        w,
                        here.site.at(opentide_semantics::env::Crumb::Part(2)),
                        rows,
                        t,
                        name,
                        ty,
                    );
                } else {
                    assert(bare_rows(rows).len() == 0);
                }
            },
            Err(stop) => {},
        }
    }
}

/// The term that refers to a plan gives the scalar of the plan's table.
pub(in crate::kql) proof fn lemma_scalar_of(
    w: World,
    plan: formal::Json,
    named: Seq<(Text, formal::Json)>,
    r: Term,
    at: Scope,
    q: Asked,
    t: Tabled,
    name: Text,
    ty: Type,
)
    requires
        gives(plan, named, q, t),
        runs(q, w, named),
        bare(at),
        any_order(t),
        t.beside is None,
        t.columns.len() > 0,
        t.columns[0] == (name, ty),
        !loose(ty),
        t.stored == Map::<Text, Text>::empty(),
        doubled(name) == name,
        forall|x: means_as::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means_as::Term::Scalar(p, c, params)
                && says_plan(plan, *p) && c == name && params.len() == 0),
    ensures
        worth_any(w, r, at, scalar_fit(q, t)),
{
    reveal(comes);
    assert forall|x: means_as::Term| #[trigger] says_term(r.formal(), x) implies comes(
        w,
        x,
        at,
        scalar_fit(q, t),
    ) by {
        assert forall|here: Scope| #[trigger] alike(here, at) implies scalar_fit(q, t)(
            term(w, x, here),
        ) by {
            lemma_scalar_at(w, plan, named, x, here, q, t, name, ty);
        }
    }
}

/// What [`Kql::scalar`](super::Kql) makes: that term, and of a `string` [`or_empty`] of it.
///
/// [`or_empty`]: super::texts::or_empty
pub(in crate::kql) proof fn lemma_scalar_made(
    w: World,
    plan: formal::Json,
    named: Seq<(Text, formal::Json)>,
    bare_term: Term,
    r: Term,
    at: Scope,
    q: Asked,
    t: Tabled,
    name: Text,
    ty: Type,
)
    requires
        gives(plan, named, q, t),
        runs(q, w, named),
        bare(at),
        any_order(t),
        t.beside is None,
        t.columns.len() > 0,
        t.columns[0] == (name, ty),
        !loose(ty),
        t.stored == Map::<Text, Text>::empty(),
        doubled(name) == name,
        ty == Type::Str ==> q.names.contains(name),
        forall|x: means_as::Term| #[trigger]
            says_term(bare_term.formal(), x) ==> (x matches means_as::Term::Scalar(p, c, params)
                && says_plan(plan, *p) && c == name && params.len() == 0),
        ty == Type::Str ==> forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, bare_term, at, may) ==> worth_any(w, r, at, mapped_text(may)),
        ty != Type::Str ==> r == bare_term,
    ensures
        worth_any(w, r, at, scalar_of(t)),
{
    let may = scalar_fit(q, t);
    lemma_scalar_of(w, plan, named, bare_term, at, q, t, name, ty);
    if ty == Type::Str {
        assert(worth_any(w, r, at, mapped_text(may)));
        assert forall|x: means_as::Term| #[trigger] says_term(r.formal(), x) implies comes(
            w,
            x,
            at,
            scalar_of(t),
        ) by {
            assert forall|f: Fate<Value>| #[trigger] mapped_text(may)(f) implies scalar_of(t)(
                f,
            ) by {
                lemma_scalar_fit_text(q, t, name, f);
            }
            lemma_wider_worth(w, x, at, mapped_text(may), scalar_of(t));
        }
    } else {
        assert forall|x: means_as::Term| #[trigger] says_term(r.formal(), x) implies comes(
            w,
            x,
            at,
            scalar_of(t),
        ) by {
            assert forall|f: Fate<Value>| #[trigger] may(f) implies scalar_of(t)(f) by {
                lemma_scalar_fit_plain(q, t, f);
            }
            lemma_wider_worth(w, x, at, may, scalar_of(t));
        }
    }
}

/// What naming a plan gives: a `ref` to the plan, which is the last with a name, and a module's
/// reader reads each.
pub(in crate::kql) open spec fn names_it(
    before: Kql,
    after: Kql,
    plan: formal::Json,
    r: formal::Json,
) -> bool {
    &&& after.s.named().len() == before.s.named().len() + 1
    &&& after.s.named() == before.s.named().push(after.s.named().last())
    &&& after.s.named().last().1 == plan
    &&& refers(r, after.s.named().last().0)
    &&& !is_named(before.s.named(), after.s.named().last().0)
    &&& forall|i: int|
        0 <= i < after.s.named().len() ==> says_some((#[trigger] after.s.named()[i]).1)
}

/// Whether a term is the first column of a table's row, whatever the table is of: what its plan
/// gives where its columns are known, in each order, and its first is of one type.
pub(in crate::kql) open spec fn reads_first(
    before: Kql,
    after: Kql,
    table: Table,
    r: Expressed,
) -> bool {
    r matches Expressed::Value(x, ty) && ty == known(table.columns@)[0].1 && plainly(x.formal())
        && no_constant(x.formal()) && forall|q: Asked, t: Tabled, w: World, at: Scope|
        #![trigger gives(table.plan.formal(), before.s.named(), q, t), worth_any(w, x, at, scalar_of(t))]
        gives(table.plan.formal(), before.s.named(), q, t) && sees(q, w) && bare(at) && plans_said(
            after.s.named(),
            w,
        ) && t.columns == known(table.columns@) && any_order(t) && t.beside is None && !loose(ty)
            && t.stored == Map::<Text, Text>::empty() && doubled(t.columns[0].0) == t.columns[0].0
            && (ty == Type::Str ==> q.names.contains(t.columns[0].0)) ==> worth_any(
            w,
            x,
            at,
            scalar_of(t),
        )
}

/// What was at hand is so still where no table of a `let` is kept, and more plans may have
/// names.
proof fn lemma_hand_unmade(before: Kql, after: Kql)
    requires
        after.made@.len() == 0,
        extends(before.s.named(), after.s.named()),
        after.s.follows() == before.s.follows(),
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
    ensures
        keeps_hand(before, after),
{
    assert forall|u: Asked| at_hand(hand(before), u) implies #[trigger] at_hand(hand(after), u) by {
        reveal(at_hand);
        reveal(remembers);
    }
}

/// A walk that keeps no table of a `let`, and what it went by, goes on.
pub(in crate::kql) proof fn lemma_read_back(before: Kql, after: Kql)
    requires
        after.made@.len() == 0 || after.made@ == before.made@,
        after.s.named() == before.s.named(),
        after.s.follows() == before.s.follows(),
        after.s.large().len() >= before.s.large().len(),
        after.work >= before.work,
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
        after.given@ == before.given@,
    ensures
        goes_on(before, after),
{
    if after.made@.len() == 0 {
        lemma_hand_unmade(before, after);
    } else {
        lemma_hand_kept(before, after);
    }
}

/// A walk that goes on twice goes on.
pub(in crate::kql) proof fn lemma_goes_then(a: Kql, b: Kql, c: Kql)
    requires
        goes_on(a, b),
        goes_on(b, c),
    ensures
        goes_on(a, c),
{
    assert forall|u: Asked| at_hand(hand(a), u) implies #[trigger] at_hand(hand(c), u) by {
        assert(at_hand(hand(b), u));
    }
}

/// The same, with what is at hand for one query.
proof fn lemma_goes_with_then(u: Asked, a: Kql, b: Kql, c: Kql)
    requires
        goes_with(u, a, b),
        goes_with(u, b, c),
    ensures
        goes_with(u, a, c),
{
}

/// A plan named apart from the others is what [`names_it`] says.
pub(in crate::kql) proof fn lemma_read_once(
    before: Kql,
    after: Kql,
    name: Text,
    plan: formal::Json,
    r: formal::Json,
)
    requires
        after.s.named() == before.s.named().push((name, plan)),
        !is_named(before.s.named(), name),
        name != "main"@,
        refers(r, name),
        says_some(plan),
        forall|i: int|
            0 <= i < before.s.named().len() ==> says_some((#[trigger] before.s.named()[i]).1),
        after.s.follows() == before.s.follows(),
        after.s.large().len() >= before.s.large().len(),
        after.work == before.work,
        after.made@ == before.made@,
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
        after.given@ == before.given@,
    ensures
        goes_on(before, after),
        names_it(before, after, plan, r),
{
    if all_apart(before.s.named()) {
        lemma_one_more_named(before.s.named(), name, plan);
    }
    lemma_hand_kept(before, after);
    assert forall|i: int| 0 <= i < after.s.named().len() implies says_some(
        (#[trigger] after.s.named()[i]).1,
    ) by {
        if i < before.s.named().len() {
            assert(after.s.named()[i] == before.s.named()[i]);
        }
    }
}

/// A run that has what the plans say has each plan that says something.
proof fn lemma_all_there(named: Seq<(Text, formal::Json)>, w: World)
    requires
        plans_said(named, w),
        forall|i: int| 0 <= i < named.len() ==> says_some((#[trigger] named[i]).1),
    ensures
        plans_there(named, w),
{
    reveal(plans_said);
    assert forall|i: int| 0 <= i < named.len() implies w.module.plans.contains_key(
        (#[trigger] named[i]).0,
    ) && says_plan(named[i].1, w.module.plans[named[i].0]) by {
        assert(says_some(named[i].1));
        let p = choose|p: means_as::Plan| says_plan(named[i].1, p);
        assert(says_plan(named[i].1, p));
        assert(super::frame::says_some(named[i].1));
    }
}

/// What reads the plan by its name is the first column of the table's row.
pub(in crate::kql) proof fn lemma_reads_first(
    before: Kql,
    after: Kql,
    table: Table,
    p: formal::Json,
    bare_term: Term,
    r: Term,
    ty: Type,
)
    requires
        names_it(before, after, table.plan.formal(), p),
        known(table.columns@).len() > 0,
        ty == known(table.columns@)[0].1,
        plainly(r.formal()),
        no_constant(r.formal()),
        forall|x: means_as::Term| #[trigger]
            says_term(bare_term.formal(), x) ==> (x matches means_as::Term::Scalar(s, c, params)
                && says_plan(p, *s) && c == known(table.columns@)[0].0 && params.len() == 0),
        ty == Type::Str ==> forall|w: World, at: Scope, may: Comes| #[trigger]
            worth_any(w, bare_term, at, may) ==> worth_any(w, r, at, mapped_text(may)),
        ty != Type::Str ==> r == bare_term,
    ensures
        reads_first(before, after, table, Expressed::Value(r, ty)),
{
    assert forall|q: Asked, t: Tabled, w: World, at: Scope|
        #![trigger gives(table.plan.formal(), before.s.named(), q, t), worth_any(w, r, at, scalar_of(t))]
        gives(table.plan.formal(), before.s.named(), q, t) && sees(q, w) && bare(at) && plans_said(
            after.s.named(),
            w,
        ) && t.columns == known(table.columns@) && any_order(t) && t.beside is None && !loose(ty)
            && t.stored == Map::<Text, Text>::empty() && doubled(t.columns[0].0) == t.columns[0].0
            && (ty == Type::Str ==> q.names.contains(t.columns[0].0)) implies worth_any(
        w,
        r,
        at,
        scalar_of(t),
    ) by {
        let name_of_plan = after.s.named().last().0;
        lemma_named_plan(p, table.plan.formal(), name_of_plan, before.s.named(), q, t);
        assert(after.s.named().last() == (name_of_plan, table.plan.formal()));
        lemma_all_there(after.s.named(), w);
        assert(runs(q, w, after.s.named()));
        lemma_scalar_made(w, p, after.s.named(), bare_term, r, at, q, t, t.columns[0].0, ty);
    }
}

/// What the walk of a pipeline leaves of a table that an expression reads is its plan's.
pub(in crate::kql) proof fn lemma_table_walked(
    before: Kql,
    clean: Kql,
    done: Kql,
    after: Kql,
    table: Table,
    of: Tabular,
)
    requires
        walks_tabular(clean, done, table, of),
        clean.s.named() == before.s.named(),
        clean.s.follows() == before.s.follows(),
        clean.s.large().len() == 0,
        clean.made@ == before.made@,
        clean.names == before.names,
        clean.told == before.told,
        clean.ordered == before.ordered,
        clean.catalog == before.catalog,
        clean.work == before.work,
        clean.given@.len() == before.given@.len(),
        done.s.large().len() == 0,
        done.work < super::MOST_WORK,
        all_apart(before.s.named()),
        after.s.named() == done.s.named(),
        after.s.follows() == done.s.follows(),
        after.s.large().len() == before.s.large().len(),
        after.work == done.work,
        after.names == before.names,
        after.told == before.told,
        after.ordered == before.ordered,
        after.catalog == before.catalog,
        done.given@ == clean.given@ ==> after.given@ == before.given@,
        after.made@.len() == 0 || after.made@ == done.made@,
    ensures
        walks_body(before, after, table, of),
{
    assert forall|q: Asked, w: World|
        #![trigger at_hand(hand(before), unbound(q)), sees(q, w)]
        at_hand(hand(before), unbound(q)) && sees(q, w) && gives_no_value(q.given)
            && covers_tabular(outside(q), of) implies {
        let u = piped(outside(q), of);
        &&& goes_with(unbound(q), before, after)
        &&& u.columns == known(table.columns@)
        &&& u.stored == Map::<Text, Text>::empty()
        &&& table.order@.len() == 0
        &&& gives(table.plan.formal(), after.s.named(), outside(q), u)
    } by {
        lemma_table_works(before, clean, done, table, of, q, w);
        lemma_at_hand(done, outside(q));
        assert(unbound(outside(q)) == unbound(q));
        lemma_hand_back(before, done, after, unbound(q));
    }
}

/// The walk of the pipeline, asked as the body is.
proof fn lemma_table_works(
    before: Kql,
    clean: Kql,
    done: Kql,
    table: Table,
    of: Tabular,
    q: Asked,
    w: World,
)
    requires
        walks_tabular(clean, done, table, of),
        clean.s.named() == before.s.named(),
        clean.s.follows() == before.s.follows(),
        clean.s.large().len() == 0,
        clean.made@ == before.made@,
        clean.names == before.names,
        clean.told == before.told,
        clean.ordered == before.ordered,
        clean.catalog == before.catalog,
        done.s.large().len() == 0,
        done.work < super::MOST_WORK,
        all_apart(before.s.named()),
        at_hand(hand(before), unbound(q)),
        sees(q, w),
        gives_no_value(q.given),
        covers_tabular(outside(q), of),
    ensures
        moves_on(clean, done),
        all_apart(done.s.named()),
        piped(outside(q), of).columns == known(table.columns@),
        piped(outside(q), of).stored == Map::<Text, Text>::empty(),
        table.order@.len() == 0,
        gives(table.plan.formal(), done.s.named(), outside(q), piped(outside(q), of)),
        knows(done, outside(q)),
{
    let there = outside(q);
    assert(unbound(there) == unbound(q));
    assert(hand(clean) == hand(before));
    assert(given_everywhere(clean.given@, there.given, there, clean.s.named())) by {
        reveal(given_always);
        reveal(given_holds);
    }
    lemma_knows_at_hand(clean, there);
    assert(sees(there, w));
    assert(makes(clean, done, table, there, piped(there, of)));
}

/// What a covered `toscalar` says of its body.
proof fn lemma_body_read(k: Kql, row: Row, q: Asked, of: Expr, t: Tabular)
    requires
        asked(k, row, q),
        covered(q, of),
        of.says matches Says::Scalar(body) && *body == t,
    ensures
        at_hand(hand(k), unbound(q)),
        reads_well(outside(q), t),
{
    assert((q.reads)(q.given, t));
    let u = unbound(q);
    assert(sound(u)) by {
        reveal(at_hand);
    }
    reveal(sound);
    assert((u.reads)(q.given, t));
    assert(Asked { given: q.given, ..u } == outside(q));
}

/// A `toscalar` of what has no rows by its writing is not covered.
pub(in crate::kql) proof fn lemma_toscalar_stageless(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    r: Expressed,
)
    requires
        of.says matches Says::Scalar(body) && !is_rows(Seq::empty(), *body),
    ensures
        walks(k, row0, after, row1, of, r),
{
    if let Says::Scalar(body) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row0, q), asks(q, w, at)]
            asked(k, row0, q) && asks(q, w, at) implies !covered(q, of) by {
            if covered(q, of) {
                lemma_body_read(k, row0, q, of, *body);
            }
        }
    }
}

/// Where the walk had no room for the table, the query is one box.
pub(in crate::kql) proof fn lemma_toscalar_unread(
    k: Kql,
    mid: Kql,
    after: Kql,
    row: Row,
    of: Expr,
    r: Expressed,
)
    requires
        goes_on(k, mid),
        goes_on(mid, after),
        mid.s.large().len() > k.s.large().len(),
    ensures
        walks(k, row, after, row, of, r),
{
    lemma_goes_then(k, mid, after);
}

/// Such a pipeline is one that the walk of it reads, and its table has a column.
proof fn lemma_unnamed_read(
    k: Kql,
    mid: Kql,
    row: Row,
    of: Expr,
    table: Table,
    body: Tabular,
    q: Asked,
    w: World,
)
    requires
        of.says matches Says::Scalar(one) && *one == body,
        walks_body(k, mid, table, body),
        asked(k, row, q),
        sees(q, w),
        covered(q, of),
    ensures
        goes_with(unbound(q), k, mid),
        table.columns@.len() > 0,
{
    lemma_body_read(k, row, q, of, body);
    let u = piped(outside(q), body);
    assert(goes_with(unbound(q), k, mid));
    assert(u.columns == known(table.columns@));
}

/// The same where the walk named no plan of the table's.
pub(in crate::kql) proof fn lemma_toscalar_unnamed(
    k: Kql,
    mid: Kql,
    after: Kql,
    row: Row,
    of: Expr,
    table: Table,
    r: Expressed,
)
    requires
        of.says matches Says::Scalar(body) && walks_body(k, mid, table, *body),
        goes_on(mid, after),
        table.columns@.len() > 0 ==> after.s.large().len() > mid.s.large().len(),
    ensures
        walks(k, row, after, row, of, r),
{
    hide(covered);
    hide(walks_body);
    if let Says::Scalar(body) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row, q), asks(q, w, at)]
            asked(k, row, q) && asks(q, w, at) && covered(q, of) implies {
            &&& goes_with(unbound(q), k, after)
            &&& !ready(q, w, k, after)
        } by {
            assert(sees(q, w));
            lemma_unnamed_read(k, mid, row, of, table, *body, q, w);
        }
    }
}

/// A pipeline that sorts nothing is walked as it means, with the columns of its shape.
proof fn lemma_body_tabled(there: Asked, t: Tabular)
    requires
        covers_tabular(there, t),
        !sorts(t.stages@),
    ensures
        piped(there, t) == tabled(there, t),
        piped(there, t).columns == shape(there, t).columns,
        piped(there, t).beside is None,
{
    let n = t.stages@.len();
    lemma_staged(there, t, n);
    assert forall|i: int| 0 <= i < n implies !((#[trigger] t.stages@[i]).is is Sort) by {}
}

/// What KQL says a `toscalar` is.
proof fn lemma_scalar_says(q: Asked, of: Expr, t: Tabular)
    requires
        of.says matches Says::Scalar(body) && *body == t,
    ensures
        meaning::value(q, of) == scalar_of(tabled(outside(q), t)),
        shape(outside(q), t).columns.len() > 0 ==> type_of(q, of) == shape(
            outside(q),
            t,
        ).columns[0].1,
        constant(q, of) is None,
{
}

/// A value of the type and of the outcomes of an expression that is no constant means it.
proof fn lemma_value_means(q: Asked, w: World, at: Scope, of: Expr, x: Term, ty: Type, may: Comes)
    requires
        meaning::value(q, of) == may,
        type_of(q, of) == ty,
        constant(q, of) is None,
        no_constant(x.formal()),
        worth_any(w, x, at, may),
    ensures
        means(Expressed::Value(x, ty), q, w, at, of),
{
}

/// What the walk of the body leaves, asked where the `toscalar` stands.
proof fn lemma_body_walked(k: Kql, mid: Kql, table: Table, t: Tabular, row: Row, q: Asked, w: World)
    requires
        walks_body(k, mid, table, t),
        asked(k, row, q),
        sees(q, w),
        at_hand(hand(k), unbound(q)),
        reads_well(outside(q), t),
    ensures
        goes_with(unbound(q), k, mid),
        piped(outside(q), t).columns == known(table.columns@),
        piped(outside(q), t).stored == Map::<Text, Text>::empty(),
        table.order@.len() == 0,
        gives(table.plan.formal(), mid.s.named(), outside(q), piped(outside(q), t)),
{
    assert(gives_no_value(q.given));
}

/// What [`reads_first`] says of one table that the plan gives.
proof fn lemma_first_read(
    before: Kql,
    after: Kql,
    table: Table,
    x: Term,
    ty: Type,
    q: Asked,
    u: Tabled,
    w: World,
    at: Scope,
)
    requires
        reads_first(before, after, table, Expressed::Value(x, ty)),
        gives(table.plan.formal(), before.s.named(), q, u),
        sees(q, w),
        bare(at),
        plans_said(after.s.named(), w),
        u.columns == known(table.columns@),
        any_order(u),
        u.beside is None,
        u.columns.len() > 0,
        !loose(u.columns[0].1),
        u.stored == Map::<Text, Text>::empty(),
        doubled(u.columns[0].0) == u.columns[0].0,
        u.columns[0].1 == Type::Str ==> q.names.contains(u.columns[0].0),
    ensures
        ty == u.columns[0].1,
        no_constant(x.formal()),
        worth_any(w, x, at, scalar_of(u)),
{
}

/// The value read of the table that the body gives is what the `toscalar` means.
proof fn lemma_toscalar_read(
    mid: Kql,
    after: Kql,
    of: Expr,
    t: Tabular,
    table: Table,
    x: Term,
    ty: Type,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says matches Says::Scalar(body) && *body == t,
        reads_well(outside(q), t),
        reads_first(mid, after, table, Expressed::Value(x, ty)),
        piped(outside(q), t).columns == known(table.columns@),
        piped(outside(q), t).stored == Map::<Text, Text>::empty(),
        gives(table.plan.formal(), mid.s.named(), outside(q), piped(outside(q), t)),
        asks(q, w, at),
        plans_said(after.s.named(), w),
    ensures
        means(Expressed::Value(x, ty), q, w, at, of),
{
    let there = outside(q);
    let u = piped(there, t);
    assert(sees(there, w));
    assert(bare(at));
    lemma_body_tabled(there, t);
    lemma_first_read(mid, after, table, x, ty, there, u, w, at);
    lemma_scalar_says(q, of, t);
    lemma_value_means(q, w, at, of, x, ty, scalar_of(u));
}

/// The walk of a `toscalar`, asked of one query.
proof fn lemma_toscalar_at(
    k: Kql,
    mid: Kql,
    after: Kql,
    row: Row,
    of: Expr,
    t: Tabular,
    table: Table,
    r: Expressed,
    q: Asked,
    w: World,
    at: Scope,
)
    requires
        of.says matches Says::Scalar(body) && *body == t,
        walks_body(k, mid, table, t),
        goes_with(unbound(q), mid, after),
        table.columns@.len() > 0,
        table.order@.len() == 0 ==> reads_first(mid, after, table, r),
        asked(k, row, q),
        asks(q, w, at),
        covered(q, of),
    ensures
        goes_with(unbound(q), k, after),
        ready(q, w, k, after) ==> means(r, q, w, at, of),
{
    lemma_body_read(k, row, q, of, t);
    assert(sees(q, w));
    lemma_body_walked(k, mid, table, t, row, q, w);
    lemma_goes_with_then(unbound(q), k, mid, after);
    if ready(q, w, k, after) {
        if let Expressed::Value(x, ty) = r {
            lemma_toscalar_read(mid, after, of, t, table, x, ty, q, w, at);
        }
    }
}

/// The walk of a `toscalar`: its table, and the value read of it.
pub(in crate::kql) proof fn lemma_toscalar(
    k: Kql,
    mid: Kql,
    after: Kql,
    row: Row,
    of: Expr,
    table: Table,
    r: Expressed,
)
    requires
        of.says matches Says::Scalar(body) && walks_body(k, mid, table, *body),
        goes_on(mid, after),
        table.columns@.len() > 0,
        table.order@.len() == 0 ==> reads_first(mid, after, table, r),
    ensures
        walks(k, row, after, row, of, r),
{
    if let Says::Scalar(body) = of.says {
        assert forall|q: Asked, w: World, at: Scope|
            #![trigger asked(k, row, q), asks(q, w, at)]
            asked(k, row, q) && asks(q, w, at) && covered(q, of) implies {
            &&& goes_with(unbound(q), k, after)
            &&& ready(q, w, k, after) ==> means(r, q, w, at, of)
        } by {
            lemma_toscalar_at(k, mid, after, row, of, *body, table, r, q, w, at);
        }
    }
}

/// What [`Kql::read`](super::Kql) makes of a `toscalar` is what that made, where it is covered.
pub(in crate::kql) proof fn lemma_scalar_arm(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    of: Expr,
    made: Expressed,
    r: Expressed,
)
    requires
        of.says is Scalar,
        walks(k, row0, after, row1, of, made),
        of.says matches Says::Scalar(body) && is_rows(Seq::empty(), *body) ==> is_part(made),
        is_part(made) ==> r == made,
    ensures
        walks(k, row0, after, row1, of, r),
{
    if let Says::Scalar(body) = of.says {
        if !is_rows(Seq::empty(), *body) {
            lemma_toscalar_stageless(k, row0, after, row1, of, r);
        }
    }
}

/// The text of a row's column.
pub(in crate::kql) open spec fn text_at(row: Record, name: Text) -> Value {
    one(column(Value::Map(row), name))
}

/// Whether a value stands for the texts of a column of some rows, as a test compares with it:
/// for each of them, and for nothing else. Of no row it is the empty list.
pub(in crate::kql) open spec fn stands_for_texts(v: Value, rows: Seq<Record>, name: Text) -> bool {
    let held = compared_with(seq![v], Elements::Any);
    if rows.len() == 0 {
        v == Value::List(Seq::empty())
    } else {
        &&& forall|i: int| 0 <= i < held.len() ==> (#[trigger] held[i]) is Str
        &&& forall|i: int| 0 <= i < rows.len() ==> held.contains(text_at(#[trigger] rows[i], name))
        &&& forall|i: int|
            0 <= i < held.len() ==> exists|k: int|
                0 <= k < rows.len() && text_at(#[trigger] rows[k], name) == #[trigger] held[i]
    }
}

/// What the list of a table's texts may be: that of the rows of any outcome.
pub(in crate::kql) open spec fn texts_listed(q: Asked, t: Tabled, name: Text) -> Comes {
    |f: Fate<Value>|
        exists|rows: Fate<Seq<Record>>| #[trigger]
            (t.may)(rows) && match rows {
                Err(stop) => f == Err::<Value, Stop>(stop),
                Ok(rows) => all_fit(q, t, rows) && (f matches Ok(v) && stands_for_texts(
                    v,
                    rows,
                    name,
                )),
            }
}

/// Whether a term is the list of the texts of a table's first column, whatever the table is of.
pub(in crate::kql) open spec fn reads_texts(
    before: Kql,
    after: Kql,
    table: Table,
    x: Term,
) -> bool {
    &&& plainly(x.formal())
    &&& no_constant(x.formal())
    &&& forall|q: Asked, t: Tabled, w: World, at: Scope|
        #![trigger gives(table.plan.formal(), before.s.named(), q, t), asks(q, w, at)]
        gives(table.plan.formal(), before.s.named(), q, t) && sees(q, w) && bare(at) && plans_said(
            after.s.named(),
            w,
        ) && t.columns == known(table.columns@) && t.beside is None && t.stored == Map::<
            Text,
            Text,
        >::empty() && doubled(t.columns[0].0) == t.columns[0].0 && q.names.contains(t.columns[0].0)
            && holds_texts(q, t) ==> worth_any(w, x, at, texts_listed(q, t, t.columns[0].0))
}

/// What `in` and `!in` of a text and a list made of a table's texts promise: what KQL says of
/// the members of the table's first column.
pub(in crate::kql) open spec fn tells_rows(
    rows: RowsSay,
    op: Text,
    left: (Term, Type),
    x: Term,
    r: Predicate,
) -> bool {
    left.1 == Type::Str && no_constant(x.formal()) && (op == "in"@ || op == "!in"@) ==> forall|
        q: Asked,
        w: World,
        at: Scope,
        a: Comes,
        t: Tabled,
    |
        #![trigger asks(q, w, at), worth_any(w, left.0, at, a), column_members(t)]
        q.rows == rows && asks(q, w, at) && worth_any(w, left.0, at, a) && no_list(a, false)
            && no_stop(a) && gives_texts(a) && t.columns.len() > 0 && t.columns[0].1 == Type::Str
            && t.stored == Map::<Text, Text>::empty() && doubled(t.columns[0].0) == t.columns[0].0
            && q.names.contains(t.columns[0].0) && worth_any(
            w,
            x,
            at,
            texts_listed(q, t, t.columns[0].0),
        ) ==> may_be(w, r, at, among(q, op, a, Type::Str, constant_in(left.0), column_members(t)))
}

/// Whether `t` is the bare name of a table of a `let` that the reader gives as covered.
spec fn names_a_let(q: Asked, t: Tabular) -> bool {
    &&& t.stages@.len() == 0
    &&& ((*t.source).is matches super::tree::Primary::Named(name) && found(
        q.columns,
        name.text@,
    ) is None && (name.stands matches super::tree::Stands::Let(one) && one.of is Table))
    &&& (q.reads)(q.given, t)
}

/// `toscalar(T)` of a table with a first column of `long` is covered, and what the reader
/// gave of `T` is what soundness asks of it.
proof fn check_a_plain_toscalar_is_covered(q: Asked, e: Expr, t: Box<Tabular>)
    requires
        e.says == Says::Scalar(t),
        names_a_let(q, *t),
        super::sourced::covers_source(outside(q), *t.source),
        gives_no_value(q.given),
        ({
            let u = piped(outside(q), *t);
            &&& any_order(u)
            &&& !u.untold
            &&& u.columns.len() > 0
            &&& u.columns[0].1 == Type::Long
            &&& doubled(u.columns[0].0) == u.columns[0].0
        }),
    ensures
        covered(q, e),
        reads_well(outside(q), *t),
{
}

/// `s in (T)` of a text column and a table of one column of texts is covered, where `s` of
/// the row holds a text or nothing.
proof fn check_a_plain_in_a_table_is_covered(
    q: Asked,
    e: Expr,
    op: String,
    left: Box<Expr>,
    s: super::tree::Name,
    t: Box<Tabular>,
)
    requires
        q.group is None,
        e.says == Says::Among(op, left, Set::Table(t)),
        op@ == "in"@,
        left.says == Says::Name(s),
        found(q.columns, s.text@) == Some(Type::Str),
        doubled(s.text@) == s.text@,
        q.names.contains(s.text@),
        ({
            let held = one(column(Value::Map(q.row), kept_as(q.stored, s.text@)));
            held is Str || held is Missing
        }),
        names_a_let(q, *t),
        super::sourced::covers_source(outside(q), *t.source),
        gives_no_value(q.given),
        ({
            let u = piped(outside(q), *t);
            &&& any_order(u)
            &&& !u.untold
            &&& u.columns.len() == 1
            &&& u.columns[0].1 == Type::Str
            &&& doubled(u.columns[0].0) == u.columns[0].0
            &&& q.names.contains(u.columns[0].0)
            &&& holds_texts(outside(q), u)
        }),
    ensures
        covered(q, e),
        reads_well(outside(q), *t),
{
    let a = meaning::value(q, *left);
    assert(covered(q, *left) && type_of(q, *left) == Type::Str);
    assert forall|v: Value| #[trigger] a(Ok(v)) implies one(v) is Str || one(v) is Missing by {
        reveal_with_fuel(one, 2);
    }
    assert(no_list(a, false));
    assert(no_stop(a));
    assert(gives_texts(a));
    assert(super::frame::among_rows(q, op@, *left, Set::Table(t)));
}

} // verus!
