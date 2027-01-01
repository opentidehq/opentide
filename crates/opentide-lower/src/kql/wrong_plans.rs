//! That the theorem of a whole query says something (#5243): of a few plain queries, rows that
//! a plan gives which leaves a stage out are not among those that the meaning allows, so a
//! module with such a plan does not meet [`answers`](super::sourced::answers).
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Event, Fate, Scope, Stop, each_row};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::nodes::event_row;
use opentide_semantics::value::{Record, Text, Value, column, in_order};
use vstd::prelude::*;

use super::Kql;
use super::compared::{no_list, relation_of};
use super::counted::covers_count;
use super::frame::holds;
use super::frame::{compares, covered, lemma_no_text_operator, lemma_test_of_sides};
use super::meaning::tables::rows::{
    Rows, events_of, exactly, in_any_order, in_order_of, picks, reorders, row_by_row, set_value,
    then,
};
use super::meaning::tables::{
    self, all_kept, as_kql_has, at_row, source, staged, tabled, where_at, where_rows,
};
use super::meaning::values::{equality, order_op};
use super::meaning::{Asked, Tabled};
use super::meaning::{constant, found, kept_as, plain, test, type_of, value};
use super::sourced::{
    answers, covers_source, covers_tabular, covers_workspace, fits_table, gives_allowed,
    is_plain_name, knows, query_rows,
};
use super::staged::{all_fit, bare, bare_rows, covers_stage, covers_where, fits_row, sees};
use super::tree::{Does, Expr, Primary, Query, Says, Stands, Tabular};
use super::types::Type;
use crate::esql::value::doubled;
use crate::form::Constant;
use crate::session::{Lowered, Refused};
use crate::told::applied::lemma_event_row_in_order;
use crate::told::outcomes::just;
use crate::words::Truth;
use opentide_semantics::module::Op;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ------------------------------------------------------------------ the table and the queries
/// The columns of a table with one `long` column, `n`.
spec fn one_long() -> Seq<(Text, Type)> {
    seq![("n"@, Type::Long)]
}

/// Whether the catalogue knows a table to have that column alone, and its events are in order.
spec fn is_one_long(q: Asked, name: Text) -> bool {
    &&& is_plain_name(name)
    &&& (q.catalog)(name) == Some(one_long())
    &&& forall|i: int|
        0 <= i < q.events.len() && (#[trigger] q.events[i]).source == name ==> in_order(
            q.events[i].fields,
        )
}

/// The rows of the table, as KQL has them.
spec fn rows_of(q: Asked, name: Text) -> Seq<Record> {
    events_of(q.events, name).map_values(|row: Record| as_kql_has(all_kept(q, one_long()), row))
}

/// Whether a pipeline begins with the table's name and has one stage.
spec fn one_stage(of: Tabular, name: Text) -> bool {
    &&& of.source.is matches Primary::Named(n) && n.stands is Nothing && n.text@ == name
    &&& of.stages@.len() == 1
}

/// Whether it is `name | where false`.
spec fn where_false(of: Tabular, name: Text) -> bool {
    &&& one_stage(of, name)
    &&& of.stages@[0].is matches Does::Where(Some(e)) && (e.says matches Says::Literal(l)
        && l.value matches Some((c, ty)) && c == Constant::Bool(false) && ty == Type::Bool)
}

/// Whether it is `name | count`.
spec fn counts(of: Tabular, name: Text, column: Text) -> bool {
    &&& one_stage(of, name)
    &&& of.stages@[0].is matches Does::Count(c) && c@ == column
    &&& doubled(column) == column
}

/// The one row that says how many rows there are.
spec fn count_row(column: Text, n: int) -> Seq<Record> {
    seq![set_value(Map::empty(), Seq::empty(), column, Value::Int(n))]
}

// ------------------------------------------------------------------ both are covered
/// The proof covers the table, and its rows come as the events do, in every order.
proof fn lemma_table(q: Asked, of: Tabular, name: Text)
    requires
        is_one_long(q, name),
        one_stage(of, name),
    ensures
        covers_source(q, *of.source),
        source(q, *of.source).columns == one_long(),
        source(q, *of.source).may == in_any_order(exactly(Ok(rows_of(q, name)))),
        staged(q, of, 0).may == source(q, *of.source).may,
        staged(q, of, 0).columns == one_long(),
        staged(q, of, 0).stored == Map::<Text, Text>::empty(),
{
    reveal_strlit("n");
    reveal_with_fuel(covers_source, 2);
    reveal_with_fuel(source, 2);
    reveal_with_fuel(tables::shapes::shape_source, 2);
    assert(doubled("n"@) == "n"@);
    assert(fits_table(q, name, one_long()));
    assert(covers_workspace(q, name));
}

/// The proof covers `T | where false`.
proof fn check_where_false_is_covered(q: Asked, of: Tabular, name: Text)
    requires
        is_one_long(q, name),
        where_false(of, name),
    ensures
        covers_tabular(q, of),
{
    lemma_table(q, of, name);
    let stage = of.stages@[0];
    let t = source(q, *of.source);
    if let Does::Where(Some(e)) = stage.is {
        assert forall|at: Asked| #[trigger] holds(at, e) by {}
        let rows = seq![Seq::<(Text, Value)>::empty()];
        reveal_with_fuel(found, 2);
        assert(fits_row(q, t, rows[0]));
        assert(all_fit(q, t, rows));
        assert(holds(at_row(q, t, rows, 0), e));
        assert(covers_where(q, t, e));
    }
    assert(covers_stage(q, t, stage));
}

/// The proof covers `T | count`.
proof fn check_a_count_is_covered(q: Asked, of: Tabular, name: Text, column: Text)
    requires
        is_one_long(q, name),
        counts(of, name, column),
    ensures
        covers_tabular(q, of),
{
    lemma_table(q, of, name);
    assert(covers_count(column));
    assert(covers_stage(q, source(q, *of.source), of.stages@[0]));
}

/// A table with an event has a row.
proof fn lemma_some_row(q: Asked, name: Text, v: Event)
    requires
        q.events.contains(v),
        v.source == name,
    ensures
        rows_of(q, name).len() > 0,
{
    let of_name = |e: Event| e.source == name;
    let k = choose|k: int| 0 <= k < q.events.len() && q.events[k] == v;
    q.events.lemma_filter_contains(of_name, k);
    assert(events_of(q.events, name).len() > 0);
}

/// Rows may come as they are.
proof fn lemma_as_they_come(rows: Seq<Record>)
    ensures
        in_any_order(exactly(Ok(rows)))(Ok(rows)),
{
    let order = Seq::new(rows.len(), |i: int| i);
    assert(opentide_semantics::env::is_order(order, rows.len()));
    assert(in_order_of(rows, order) =~= rows);
    assert(reorders(exactly(Ok(rows)), Ok(rows), order, Ok(rows)));
}

/// The table's rows are ones that a stage may be asked of.
proof fn lemma_rows_fit(q: Asked, t: Tabled, name: Text)
    requires
        is_one_long(q, name),
        t.columns == one_long(),
    ensures
        all_fit(q, t, rows_of(q, name)),
{
    reveal_with_fuel(found, 2);
    let all = rows_of(q, name);
    assert forall|i: int| 0 <= i < all.len() implies fits_row(q, t, #[trigger] all[i]) by {
        lemma_row_in_order(q, name, i);
    }
}

/// Each row of the table has its columns in order.
proof fn lemma_row_in_order(q: Asked, name: Text, i: int)
    requires
        is_one_long(q, name),
        0 <= i < rows_of(q, name).len(),
    ensures
        in_order(rows_of(q, name)[i]),
{
    let of_name = |e: Event| e.source == name;
    let events = q.events.filter(of_name);
    let v = events[i];
    q.events.lemma_filter_pred(of_name, i);
    q.events.lemma_filter_contains_rev(of_name, v);
    assert(v.source == name && q.events.contains(v));
    let k = choose|k: int| 0 <= k < q.events.len() && q.events[k] == v;
    assert(in_order(q.events[k].fields));
    assert(all_kept(q, one_long()) =~= Seq::empty()) by {
        reveal_with_fuel(tables::texts_kept, 2);
        reveal_strlit("n");
        reveal_strlit("Type");
        reveal_strlit("TimeGenerated");
        reveal_strlit("Timestamp");
    }
    lemma_event_row_in_order(v);
    assert(rows_of(q, name)[i] == as_kql_has(all_kept(q, one_long()), event_row(v)));
}

// ------------------------------------------------------------------ what the meaning allows
/// Of rows that each give none, none come.
proof fn lemma_none_come(n: nat, pick: spec_fn(int) -> Fate<Seq<Record>>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] pick(i) == Ok::<Seq<Record>, Stop>(Seq::empty()),
    ensures
        each_row(n, pick) == Ok::<Seq<Record>, Stop>(Seq::empty()),
    decreases n,
{
    if n > 0 {
        lemma_none_come((n - 1) as nat, pick);
        assert(pick(n - 1) == Ok::<Seq<Record>, Stop>(Seq::empty()));
        assert(Seq::<Record>::empty() + Seq::<Record>::empty() =~= Seq::<Record>::empty());
    }
}

/// Whether each row of each outcome of the table is one of its rows.
proof fn lemma_of_the_table(q: Asked, name: Text, may: Rows, rows: Seq<Record>, i: int)
    requires
        may == in_any_order(exactly(Ok(rows_of(q, name)))),
        may(Ok(rows)),
        0 <= i < rows.len(),
    ensures
        exists|k: int| 0 <= k < rows_of(q, name).len() && rows[i] == #[trigger] rows_of(q, name)[k],
{
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(exactly(Ok(rows_of(q, name))), h, order, Ok(rows));
    assert(rows[i] == rows_of(q, name)[order[i]]);
}

/// Where the condition is false of every row, `where` gives no row, and nothing else: no
/// other rows and no stop.
proof fn lemma_nothing_passes(q: Asked, of: Query, name: Text, e: Expr, f: Fate<Seq<Record>>)
    requires
        is_one_long(q, name),
        one_stage(of.body, name),
        of.body.stages@[0].is == Does::Where(Some(e)),
        forall|rows: Seq<Record>, i: int, said: Fate<Truth>|
            (staged(q, of.body, 0).may)(Ok(rows)) && 0 <= i < rows.len() && #[trigger] test(
                at_row(q, staged(q, of.body, 0), rows, i),
                e,
            )(said) ==> said == Ok::<Truth, Stop>(Truth::False),
        query_rows(q, of)(f),
    ensures
        f == Ok::<Seq<Record>, Stop>(Seq::empty()),
{
    let body = of.body;
    lemma_table(q, body, name);
    assert(!(body.stages@[0].is is Sort));
    let before = staged(q, body, 0);
    assert(staged(q, body, 1).may == then(before.may, where_rows(q, before, e))) by {
        reveal_with_fuel(staged, 2);
    }
    assert(then(before.may, where_rows(q, before, e))(f));
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        (before.may)(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(rs) => where_rows(q, before, e)(rs)(f),
        };
    assert(g is Ok) by {
        let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
            reorders(exactly(Ok(rows_of(q, name))), h, order, g);
    }
    let rows = g->Ok_0;
    let one = where_at(q, before, e, rows);
    let pick = choose|pick: spec_fn(int) -> Fate<Seq<Record>>| #[trigger]
        picks(rows.len(), one, pick, f);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] pick(i) == Ok::<Seq<Record>, Stop>(
        Seq::empty(),
    ) by {
        assert(one(i, pick(i)));
        let said = choose|said: Fate<Truth>| #[trigger]
            test(at_row(q, before, rows, i), e)(said) && pick(i) == match said {
                Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![rows[i]]),
                Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
                Err(stop) => Err::<Seq<Record>, Stop>(stop),
            };
        assert(said == Ok::<Truth, Stop>(Truth::False));
    }
    lemma_none_come(rows.len(), pick);
}

/// `T | where false` gives no row, and nothing else.
proof fn check_where_false_gives_none(q: Asked, of: Query, name: Text, f: Fate<Seq<Record>>)
    requires
        is_one_long(q, name),
        where_false(of.body, name),
        query_rows(q, of)(f),
    ensures
        f == Ok::<Seq<Record>, Stop>(Seq::empty()),
{
    if let Does::Where(Some(e)) = of.body.stages@[0].is {
        lemma_nothing_passes(q, of, name, e, f);
    }
}

/// `T | count` gives the number of the table's rows, and nothing else.
proof fn check_a_count_gives_the_number(
    q: Asked,
    of: Query,
    name: Text,
    column: Text,
    f: Fate<Seq<Record>>,
)
    requires
        is_one_long(q, name),
        counts(of.body, name, column),
        query_rows(q, of)(f),
    ensures
        f == Ok::<Seq<Record>, Stop>(count_row(column, rows_of(q, name).len() as int)),
{
    let body = of.body;
    lemma_table(q, body, name);
    assert(!(body.stages@[0].is is Sort));
    let before = staged(q, body, 0);
    let step = |rows: Seq<Record>| exactly(Ok(count_row(column, rows.len() as int)));
    assert((staged(q, body, 1).may)(f));
    let g = choose|g: Fate<Seq<Record>>| #[trigger]
        (before.may)(g) && match g {
            Err(stop) => f == Err::<Seq<Record>, Stop>(stop),
            Ok(rows) => f == Ok::<Seq<Record>, Stop>(count_row(column, rows.len() as int)),
        };
    let (h, order) = choose|h: Fate<Seq<Record>>, order: Seq<int>| #[trigger]
        reorders(exactly(Ok(rows_of(q, name))), h, order, g);
    assert(g->Ok_0.len() == rows_of(q, name).len());
}

// ------------------------------------------------------------------ the wrong plans
/// The rows of the whole table are not among those of `T | where false`, where it has a row:
/// a plan that leaves the `where` out gives what is not allowed.
proof fn check_a_left_out_where_is_refused(q: Asked, of: Query, name: Text, v: Event)
    requires
        is_one_long(q, name),
        where_false(of.body, name),
        q.events.contains(v),
        v.source == name,
    ensures
        covers_tabular(q, of.body),
        !query_rows(q, of)(Ok(rows_of(q, name))),
{
    check_where_false_is_covered(q, of.body, name);
    lemma_some_row(q, name, v);
    if query_rows(q, of)(Ok(rows_of(q, name))) {
        check_where_false_gives_none(q, of, name, Ok(rows_of(q, name)));
    }
}

/// A count of one more than the table has is not allowed.
proof fn check_a_wrong_count_is_refused(q: Asked, of: Query, name: Text, column: Text)
    requires
        is_one_long(q, name),
        counts(of.body, name, column),
    ensures
        covers_tabular(q, of.body),
        !query_rows(q, of)(Ok(count_row(column, rows_of(q, name).len() as int + 1))),
{
    check_a_count_is_covered(q, of.body, name, column);
    let n = rows_of(q, name).len() as int;
    let wrong = count_row(column, n + 1);
    if query_rows(q, of)(Ok(wrong)) {
        check_a_count_gives_the_number(q, of, name, column, Ok(wrong));
        assert(wrong[0] == count_row(column, n)[0]);
        let at = kept_as(Map::empty(), column);
        assert(wrong[0].last() == (at, Value::Int(n + 1)));
        assert(count_row(column, n)[0].last() == (at, Value::Int(n)));
    }
}

/// So the theorem is false of a module whose main plan gives the whole table for
/// `T | where false`: it does not answer the query.
proof fn check_a_module_without_the_where_does_not_answer(
    k: Kql,
    of: Query,
    it: Lowered,
    q: Asked,
    w: World,
    at: Scope,
    name: Text,
    v: Event,
)
    requires
        k.level < super::MOST_LEVELS && k.s.named().len() == 0 && k.made@.len() == 0,
        it.as_drafted && it.unread@.len() == 0 && it.large@.len() == 0,
        knows(k, q) && sees(q, w) && w.module == it.module@ && w.left >= w.module.plans.dom().len()
            && bare(at),
        is_one_long(q, name),
        where_false(of.body, name),
        q.events.contains(v),
        v.source == name,
        table(w, w.module.plans["main"@], at) matches Ok(rows) && bare_rows(rows) == rows_of(
            q,
            name,
        ),
    ensures
        !answers(k, of, Ok::<Lowered, Refused>(it)),
{
    check_a_left_out_where_is_refused(q, of, name, v);
    assert(!gives_allowed(q, of, w, at));
}

// ------------------------------------------------------------------ a comparison
/// Whether it is `name | where n > 5`.
spec fn where_over_five(of: Tabular, name: Text) -> bool {
    &&& one_stage(of, name)
    &&& of.stages@[0].is matches Does::Where(Some(e)) && (e.says matches Says::Compare(
        op,
        left,
        right,
    ) && op@ == ">"@ && (left.says matches Says::Name(column) && column.text@ == "n"@) && (
    right.says matches Says::Literal(l) && l.value matches Some((c, ty)) && c == Constant::Int(5)
        && ty == Type::Long))
}

/// Whether every row of the table holds 3 in `n`.
spec fn all_three(q: Asked, name: Text) -> bool {
    forall|i: int|
        0 <= i < rows_of(q, name).len() ==> column(Value::Map(#[trigger] rows_of(q, name)[i]), "n"@)
            == Value::Int(3)
}

/// Whether it is `n > 5`.
spec fn is_over_five(e: Expr, left: Expr, right: Expr) -> bool {
    &&& e.says matches Says::Compare(op, x, y) && op@ == ">"@ && *x == left && *y == right
    &&& left.says matches Says::Name(column) && column.text@ == "n"@
    &&& right.says matches Says::Literal(l) && l.value matches Some((c, ty)) && c == Constant::Int(
        5,
    ) && ty == Type::Long
}

/// What the two sides of `n > 5` come to, of a row that holds 3.
proof fn lemma_sides(at: Asked, e: Expr, left: Expr, right: Expr)
    requires
        is_over_five(e, left, right),
        at.columns == one_long(),
        at.stored == Map::<Text, Text>::empty(),
        column(Value::Map(at.row), "n"@) == Value::Int(3),
    ensures
        found(at.columns, "n"@) == Some(Type::Long),
        type_of(at, left) == Type::Long,
        type_of(at, right) == Type::Long,
        constant(at, left) is None,
        constant(at, right) == Some(Value::Int(5)),
        value(at, left) == just(Value::Int(3)),
        value(at, right) == just(Value::Int(5)),
{
    reveal_strlit("n");
    assert(doubled("n"@) == "n"@);
    reveal_with_fuel(found, 2);
    assert(kept_as(at.stored, "n"@) == "n"@);
    assert(value(at, left) == plain(at, left));
    assert(value(at, right) == plain(at, right));
}

/// The proof covers `n > 5` of such a row.
proof fn lemma_five_covered(at: Asked, e: Expr, left: Expr, right: Expr)
    requires
        is_over_five(e, left, right),
        at.columns == one_long(),
        at.stored == Map::<Text, Text>::empty(),
        column(Value::Map(at.row), "n"@) == Value::Int(3),
    ensures
        holds(at, e),
{
    lemma_sides(at, e, left, right);
    reveal_strlit("n");
    assert(doubled("n"@) == "n"@);
    letters!["==" "!=" "<>" "<" "<=" ">" ">="];
    assert(relation_of(">"@) is Some);
    assert(!equality(">"@));
    assert(covered(at, left));
    assert(covered(at, right));
    assert(no_list(just(Value::Int(3)), false));
    assert(no_list(just(Value::Int(5)), false));
    assert(compares(at, ">"@, left, right));
}

/// And it is false of such a row, and nothing else.
proof fn lemma_five_false(at: Asked, e: Expr, left: Expr, right: Expr, said: Fate<Truth>)
    requires
        is_over_five(e, left, right),
        at.columns == one_long(),
        at.stored == Map::<Text, Text>::empty(),
        column(Value::Map(at.row), "n"@) == Value::Int(3),
        test(at, e)(said),
    ensures
        said == Ok::<Truth, Stop>(Truth::False),
{
    lemma_sides(at, e, left, right);
    letters!["==" "!=" "<>" "<" "<=" ">" ">="];
    assert(relation_of(">"@) is Some);
    assert(!equality(">"@));
    lemma_no_text_operator(">"@);
    lemma_test_of_sides(at, e, ">"@, left, right);
    assert(order_op(">"@) == Some(Op::Gt));
}

/// The proof covers `T | where n > 5` of rows that all hold 3.
proof fn check_a_comparison_is_covered(q: Asked, of: Tabular, name: Text, v: Event)
    requires
        is_one_long(q, name),
        where_over_five(of, name),
        all_three(q, name),
        q.events.contains(v),
        v.source == name,
    ensures
        covers_tabular(q, of),
{
    lemma_table(q, of, name);
    lemma_some_row(q, name, v);
    if let Does::Where(Some(e)) = of.stages@[0].is {
        let (left, right) = match e.says {
            Says::Compare(_, x, y) => (*x, *y),
            _ => arbitrary(),
        };
        let t = source(q, *of.source);
        let all = rows_of(q, name);
        assert(t.stored == Map::<Text, Text>::empty()) by {
            reveal_with_fuel(source, 2);
        }
        assert forall|rows: Seq<Record>, i: int|
            (t.may)(Ok(rows)) && 0 <= i < rows.len() implies #[trigger] holds(
            at_row(q, t, rows, i),
            e,
        ) by {
            lemma_of_the_table(q, name, t.may, rows, i);
            lemma_five_covered(at_row(q, t, rows, i), e, left, right);
        }
        lemma_rows_fit(q, t, name);
        assert(column(Value::Map(all[0]), "n"@) == Value::Int(3));
        lemma_five_covered(at_row(q, t, all, 0), e, left, right);
        assert(covers_where(q, t, e));
        assert(covers_stage(q, t, of.stages@[0]));
    }
}

/// `T | where n > 5` of rows that all hold 3 gives none, and nothing else.
proof fn check_a_comparison_gives_none(q: Asked, of: Query, name: Text, f: Fate<Seq<Record>>)
    requires
        is_one_long(q, name),
        where_over_five(of.body, name),
        all_three(q, name),
        query_rows(q, of)(f),
    ensures
        f == Ok::<Seq<Record>, Stop>(Seq::empty()),
{
    let body = of.body;
    lemma_table(q, body, name);
    if let Does::Where(Some(e)) = body.stages@[0].is {
        let (left, right) = match e.says {
            Says::Compare(_, x, y) => (*x, *y),
            _ => arbitrary(),
        };
        let before = staged(q, body, 0);
        assert forall|rows: Seq<Record>, i: int, said: Fate<Truth>|
            (before.may)(Ok(rows)) && 0 <= i < rows.len() && #[trigger] test(
                at_row(q, before, rows, i),
                e,
            )(said) implies said == Ok::<Truth, Stop>(Truth::False) by {
            lemma_of_the_table(q, name, before.may, rows, i);
            lemma_five_false(at_row(q, before, rows, i), e, left, right, said);
        }
        lemma_nothing_passes(q, of, name, e, f);
    }
}

/// So the whole table, which a plan without the `where` gives, is not allowed.
proof fn check_a_left_out_comparison_is_refused(q: Asked, of: Query, name: Text, v: Event)
    requires
        is_one_long(q, name),
        where_over_five(of.body, name),
        all_three(q, name),
        q.events.contains(v),
        v.source == name,
    ensures
        covers_tabular(q, of.body),
        !query_rows(q, of)(Ok(rows_of(q, name))),
{
    check_a_comparison_is_covered(q, of.body, name, v);
    lemma_some_row(q, name, v);
    if query_rows(q, of)(Ok(rows_of(q, name))) {
        check_a_comparison_gives_none(q, of, name, Ok(rows_of(q, name)));
    }
}

// ------------------------------------------------------------------ what Kusto refuses
/// A comparison that Kusto refuses, `n < "a"` of a `long` column, is not covered: the meaning
/// says nothing of it, so the theorem would not either.
proof fn check_a_refused_comparison_is_left_out(at: Asked, left: Expr, right: Expr)
    requires
        left.says matches Says::Name(column) && column.text@ == "n"@,
        right.says matches Says::Literal(l) && l.value matches Some((c, ty)) && (
        c matches Constant::Text(text)) && ty == Type::Str,
        at.columns == one_long(),
    ensures
        !compares(at, "<"@, left, right),
{
    reveal_strlit("n");
    assert(doubled("n"@) == "n"@);
    reveal_with_fuel(found, 2);
    letters!["==" "!=" "<>" "<" "<=" ">" ">="];
    assert(!equality("<"@));
    assert(type_of(at, left) == Type::Long);
    assert(type_of(at, right) == Type::Str);
}

} // verus!
