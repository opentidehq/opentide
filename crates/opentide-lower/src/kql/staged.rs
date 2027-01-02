//! What a stage of a pipeline promises (#5243): what it is for a plan to give the rows that
//! KQL's meaning allows of a table, and for which stages the lowering is said to keep that.
//!
//! [`gives`] says of a plan, as it is drafted, that in every run that a meaning is asked of
//! ([`runs`]) and at every place, it gives rows that [`Tabled::may`] allows, each with the
//! texts that KQL's columns have. A stage takes such a plan and makes one that gives what
//! [`tables::step`] allows of its rows: the stages are proved apart, and a pipeline is one
//! after the other.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_core::ByteSpan;
use opentide_semantics::env::as_map;
use opentide_semantics::env::{
    Crumb, Event, Fate, Run, Scope, Site, Stop, Table as Tuples, Tuple, each_row,
};
use opentide_semantics::equation::ref_is;
use opentide_semantics::json as formal;
use opentide_semantics::keys::{first_in, last_in};
use opentide_semantics::meaning::{World, table, time_or_missing};
use opentide_semantics::module as means_as;
use opentide_semantics::truth::Truth;
use opentide_semantics::value::{Record, Text, Value, column, in_order, one};
use vstd::prelude::*;

use super::Kql;
use super::anew::base::one_of;
use super::anew::covered::{covers_apart, expansion, is_passed};
use super::applied_plan::{covers_applied, covers_applied_in_place, reads_beyond_row};
use super::around::rounds::covers_around;
use super::around::taken::takes_around;
use super::captured::{covers_parse, walks_parse};
use super::computed::{are_computed, covers_computed, hides_as, lists_apart, some_computed};
use super::counted::covers_count;
use super::cut::covers_take;
use super::distinct::{covers_distinct, lists_columns};
use super::extended::{all_given, all_new, all_own, covers_extend, walks_extend};
use super::found_alone::lone_word;
pub(in crate::kql) use super::frame::extends;
use super::frame::{
    asked, given_everywhere, given_holds, goes_on, had_room, has_its_strings, holds, known,
    lemma_given_here, lemma_said, moment, plans_said, plans_there, reads_alike, walks_test,
};
use super::grouped::{covers_groups, tells_groups};
use super::kept::{are_kept, covers_kept};
#[cfg(verus_keep_ghost)]
use super::keyed_stage::{covers_keyed, walks_keyed};
use super::matched::covers_join;
use super::meaning::tables::by_pattern;
#[cfg(verus_keep_ghost)]
use super::meaning::tables::columns_of;
use super::meaning::tables::expanded::{expanded, names_once, placed};
use super::meaning::tables::finds::text_alone;
use super::meaning::tables::rows::has_column;
use super::meaning::tables::rows::number_text;
use super::meaning::tables::rows::{picks, refused_table, row_by_row, then, with_rows};
use super::meaning::tables::shapes::shape_step;
use super::meaning::tables::unbound;
use super::meaning::tables::{at_row, has_keys, on_row, step, where_at, where_rows};
use super::meaning::values::asks;
use super::meaning::values::type_name;
use super::meaning::{Asked, Tabled, found, kept_as, outside, test};
use super::narrowed::covers_fewer;
use super::picked::alone::{covers_alone, picks_alone};
use super::picked::beside::{can_pick_beside, covers_beside, picks_beside};
use super::picked::{covers_picked, picked_by, picks_rows, shown_of};
use super::projected::{covers_project, walks_project};
use super::renamed::{covers_rename, lemma_refused, renames};
use super::rewritten::{covers_rewrite, walks_rewrite};
use super::scalar::Row;
use super::sorted::{can_sort, order_is_read};
use super::sourced::{at_hand, hand, knows, lemma_knows_on, names_of_query};
use super::spread::{are_plain_lists, covers_expand, none_cast, some_lists};
use super::starred::is_told_row;
use super::tabular::picked::can_pick;
use super::topped::covers_top;
use super::tree::{Body, Does, Expand, Expr, Item, Of, Stage, Stands};
use super::types::{Table, Type};
use super::united::covers_union;
use crate::form::{Plan, Predicate, Value as _};
use crate::made::nodes::lemma_ref_says;
use crate::made::{dressed, lemma_dressed_plan, says, says_plan};
use crate::session::{is_named, refers};
use crate::told::applied::lemma_column_there;
use crate::told::exact::{May, comes_to, heard, lemma_filter_comes_on, may_be, sifted};
use crate::told::plans::lemma_node;

#[cfg(verus_keep_ghost)]
use super::frame::goes_with;
verus! {

// ------------------------------------------------------------------ a run
/// Whether a place gives a term nothing but its row: no parameter and no element.
pub(in crate::kql) open spec fn bare(at: Scope) -> bool {
    &&& at.of == Map::<_, _>::empty()
    &&& at.elements == Map::<_, _>::empty()
}

/// [`bare`], with the parameters that a plan giving this table is given.
pub(in crate::kql) open spec fn stood(t: Tabled, at: Scope) -> bool {
    &&& bare(at)
    &&& t.beside matches Some(m) ==> at.params == m
}

/// Whether a run is of what a meaning is asked.
pub(in crate::kql) open spec fn sees(q: Asked, w: World) -> bool {
    &&& w.env == q.env
    &&& w.module.tokenizers == q.own
    &&& w.run.now == q.now
    &&& in_window(w.run) == q.events
}

/// Whether an event is in the window of a run, by its own time.
pub(in crate::kql) open spec fn is_in(run: Run, v: Event) -> bool {
    &&& match one(time_or_missing(run.start)) {
        Value::Time(t) => t < v.time || (t == v.time && first_in(run.edges)),
        _ => true,
    }
    &&& match one(time_or_missing(run.end)) {
        Value::Time(t) => v.time < t || (t == v.time && last_in(run.edges)),
        _ => true,
    }
}

/// The events that a run sees.
pub(in crate::kql) open spec fn in_window(run: Run) -> Seq<Event> {
    run.events.filter(|v: Event| is_in(run, v))
}

/// The same, where its module has these plans under their names and enough `ref`s may be
/// followed to reach each.
pub(in crate::kql) open spec fn runs(q: Asked, w: World, named: Seq<(Text, formal::Json)>) -> bool {
    sees(q, w) && plans_there(named, w) && plans_said(named, w)
}

// ------------------------------------------------------------------ what a plan gives
/// The rows of a table, without what stands behind each.
pub(in crate::kql) open spec fn bare_rows(t: Tuples) -> Seq<Record> {
    t.map_values(|one: Tuple| one.row)
}

/// Whether a row has the texts that KQL says its columns have, each under its own name, and
/// its columns in order.
pub(in crate::kql) open spec fn fits_row(q: Asked, t: Tabled, row: Record) -> bool {
    &&& in_order(row)
    &&& forall|name: Text| #[trigger]
        found(t.columns, name) == Some(Type::Str) && q.names.contains(name) ==> as_map(
            row,
        ).contains_key(kept_as(t.stored, name)) && !(one(
            as_map(row)[kept_as(t.stored, name)],
        ) is Missing)
}

/// Such a row is one that the walk of an expression may be asked of.
pub(in crate::kql) proof fn lemma_fits(q: Asked, t: Tabled, row: Record)
    requires
        fits_row(q, t, row),
    ensures
        has_its_strings(on_row(q, t, row)),
{
    let of = on_row(q, t, row);
    assert forall|name: Text| #[trigger]
        found(of.columns, name) == Some(Type::Str) && of.names.contains(name) implies !(one(
        column(Value::Map(of.row), kept_as(of.stored, name)),
    ) is Missing) by {
        assert(found(t.columns, name) == Some(Type::Str));
        lemma_column_there(row, kept_as(t.stored, name));
    }
}

/// Whether each of some rows has the texts that KQL says its columns have.
pub(in crate::kql) open spec fn all_fit(q: Asked, t: Tabled, rows: Seq<Record>) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> fits_row(q, t, #[trigger] rows[i])
}

/// Whether what a plan gives here is allowed.
pub(in crate::kql) open spec fn gives_so(
    q: Asked,
    t: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
) -> bool {
    match table(w, p, at) {
        Ok(rows) => (t.may)(Ok(bare_rows(rows))) && all_fit(q, t, bare_rows(rows)),
        Err(stop) => (t.may)(Err(stop)),
    }
}

/// Whether a plan of a draft gives rows that a meaning allows, wherever it stands.
#[verifier::opaque]
pub(in crate::kql) open spec fn gives(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
) -> bool {
    forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(t, at) ==> #[trigger] gives_so(q, t, w, p, at)
}

/// What a plan gives, at one place.
pub(in crate::kql) proof fn lemma_gives(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    w: World,
    p: means_as::Plan,
    at: Scope,
)
    requires
        gives(j, named, q, t),
        says_plan(j, p),
        runs(q, w, named),
        stood(t, at),
    ensures
        gives_so(q, t, w, p, at),
{
    reveal(gives);
}

/// Where a plan is says nothing of what it gives.
pub(in crate::kql) proof fn lemma_placed_plan(
    r: formal::Json,
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(j, named, q, t),
        dressed(r, j),
    ensures
        gives(r, named, q, t),
{
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(t, at) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        at,
    ) by {
        lemma_dressed_plan(r, j, p);
    }
}

/// "Every `ref` reads that table": a reference to a plan gives what the plan does. The plan
/// has the last name the session gave, and reads only those before it.
pub(in crate::kql) proof fn lemma_named_plan(
    r: formal::Json,
    j: formal::Json,
    name: Text,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(j, named, q, t),
        refers(r, name),
        t.beside is None,
    ensures
        gives(r, named.push((name, j)), q, t),
{
    reveal(gives);
    let more = named.push((name, j));
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, more) && stood(t, at) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        at,
    ) by {
        assert("plan"@ != "node"@) by {
            reveal_strlit("node");
            reveal_strlit("plan");
        }
        lemma_node(r, "ref"@, seq![("plan"@, formal::Json::Str(name))]);
        assert(seq![("plan"@, formal::Json::Str(name))][0].0 == "plan"@);
        lemma_ref_says(r, p);
        ref_is(w, p, at);
        assert(more[named.len() as int] == (name, j));
        let deeper = w.deeper();
        assert(runs(q, deeper, named)) by {
            assert forall|i: int| 0 <= i < named.len() implies deeper.module.plans.contains_key(
                (#[trigger] named[i]).0,
            ) && says_plan(named[i].1, deeper.module.plans[named[i].0]) by {
                assert(more[i] == named[i]);
            }
            lemma_said(named, deeper);
        }
        let there = if w.module.once.contains(name) {
            Scope::empty(Site { run: at.site.run, way: seq![Crumb::Plan(name)] })
        } else {
            Scope { site: at.site.at(Crumb::Plan(name)), ..at }
        };
        assert(bare(there));
        assert(gives_so(q, t, deeper, w.module.plans[name], there));
    }
}

/// What is allowed of a table is allowed of one that allows more, with the same columns.
pub(in crate::kql) proof fn lemma_wider_table(
    j: formal::Json,
    named: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        gives(j, named, q, t),
        u.columns == t.columns,
        u.stored == t.stored,
        u.beside == t.beside,
        forall|f: Fate<Seq<Record>>| #[trigger] (t.may)(f) ==> (u.may)(f),
    ensures
        gives(j, named, q, u),
{
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
        q,
        u,
        w,
        p,
        at,
    ) by {
        assert(gives_so(q, t, w, p, at));
        if let Ok(rows) = table(w, p, at) {
            let of = bare_rows(rows);
            assert forall|i: int| 0 <= i < of.len() implies fits_row(q, u, #[trigger] of[i]) by {
                assert(fits_row(q, t, of[i]));
            }
        }
    }
}

// ------------------------------------------------------------------ `where`
/// Whether the proof covers a condition over the rows of a table: over each that may come,
/// and over some row at all, for a table may be empty and the walk is the same.
pub(in crate::kql) open spec fn covers_where(q: Asked, t: Tabled, e: Expr) -> bool {
    &&& exists|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] holds(at_row(q, t, rows, 0), e)
    &&& forall|rows: Seq<Record>, i: int|
        (t.may)(Ok(rows)) && all_fit(q, t, rows) && 0 <= i < rows.len() ==> #[trigger] holds(
            at_row(q, t, rows, i),
            e,
        )
}

/// What `where` keeps of the row with this number, by what its condition comes to there.
pub(in crate::kql) open spec fn kept_of(rows: Seq<Record>, said: Seq<Fate<Truth>>) -> spec_fn(
    int,
) -> Fate<Seq<Record>> {
    |i: int|
        match said[i] {
            Ok(Truth::True) => Ok::<Seq<Record>, Stop>(seq![rows[i]]),
            Ok(_) => Ok::<Seq<Record>, Stop>(Seq::empty()),
            Err(stop) => Err::<Seq<Record>, Stop>(stop),
        }
}

/// What a filter gives is what `where` keeps row by row, and each row of it is one it had.
pub(in crate::kql) proof fn lemma_sifted_rows(
    q: Asked,
    t: Tabled,
    rows: Tuples,
    said: Seq<Fate<Truth>>,
    n: nat,
)
    requires
        n <= rows.len(),
        said.len() == rows.len(),
        all_fit(q, t, bare_rows(rows)),
    ensures
        match sifted(rows.take(n as int), said.take(n as int)) {
            Ok(of) => each_row(n, kept_of(bare_rows(rows), said)) == Ok::<Seq<Record>, Stop>(
                bare_rows(of),
            ) && all_fit(q, t, bare_rows(of)),
            Err(stop) => each_row(n, kept_of(bare_rows(rows), said)) == Err::<Seq<Record>, Stop>(
                stop,
            ),
        },
    decreases n,
{
    let pick = kept_of(bare_rows(rows), said);
    if n == 0 {
        assert(bare_rows(Seq::empty()) =~= Seq::<Record>::empty());
    } else {
        let k = (n - 1) as nat;
        lemma_sifted_rows(q, t, rows, said, k);
        assert(rows.take(n as int).drop_last() =~= rows.take(k as int));
        assert(said.take(n as int).drop_last() =~= said.take(k as int));
        assert(rows.take(n as int).last() == rows[k as int]);
        assert(said.take(n as int).last() == said[k as int]);
        if let Ok(done) = sifted(rows.take(k as int), said.take(k as int)) {
            assert(bare_rows(rows)[k as int] == rows[k as int].row);
            assert(bare_rows(done.push(rows[k as int])) =~= bare_rows(done) + seq![
                rows[k as int].row,
            ]);
            assert(bare_rows(done) + Seq::<Record>::empty() =~= bare_rows(done));
        }
    }
}

/// A filter whose predicate comes to what a condition means gives what `where` allows, at
/// one place.
proof fn lemma_where_here(q: Asked, t: Tabled, e: Expr, w: World, p: means_as::Plan, at: Scope)
    requires
        p matches means_as::Plan::Filter { input, condition } && gives_so(
            q,
            t,
            w,
            *input,
            at.part(0),
        ) && (table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> comes_to(
                w,
                condition,
                at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                test(at_row(q, t, bare_rows(rows), i), e),
            )),
    ensures
        gives_so(q, with_rows(t, then(t.may, where_rows(q, t, e))), w, p, at),
{
    let after = with_rows(t, then(t.may, where_rows(q, t, e)));
    if let means_as::Plan::Filter { input, condition } = p {
        let before = table(w, *input, at.part(0));
        let may = |i: int| test(at_row(q, t, bare_rows(before->Ok_0), i), e);
        lemma_filter_comes_on(w, p, at, may);
        match before {
            Err(stop) => {
                let g = Err::<Seq<Record>, Stop>(stop);
                assert((t.may)(g));
                assert(then(t.may, where_rows(q, t, e))(g));
            },
            Ok(rows) => {
                let of = bare_rows(rows);
                let said = heard(w, condition, at.part(9), rows);
                let pick = kept_of(of, said);
                lemma_sifted_rows(q, t, rows, said, rows.len());
                assert(rows.take(rows.len() as int) =~= rows);
                assert(said.take(rows.len() as int) =~= said);
                let one = where_at(q, t, e, of);
                assert forall|i: int| 0 <= i < of.len() implies one(i, #[trigger] pick(i)) by {
                    assert(may(i)(said[i]));
                }
                let f = each_row(of.len(), pick);
                assert(picks(of.len(), one, pick, f));
                assert(row_by_row(of.len(), one)(f));
                let g = Ok::<Seq<Record>, Stop>(of);
                assert((t.may)(g));
                assert(then(t.may, where_rows(q, t, e))(f));
                if let Ok(kept) = sifted(rows, said) {
                    assert forall|i: int| 0 <= i < bare_rows(kept).len() implies fits_row(
                        q,
                        after,
                        #[trigger] bare_rows(kept)[i],
                    ) by {
                        assert(fits_row(q, t, bare_rows(kept)[i]));
                    }
                }
            },
        }
    }
}

/// `where`: a filter by the test that the walk makes of its condition.
pub(in crate::kql) proof fn lemma_where(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    e: Expr,
    meets: Predicate,
    j: formal::Json,
    r: formal::Json,
    q: Asked,
    t: Tabled,
)
    requires
        walks_test(k, row0, after, row1, e, meets),
        reads_table(k, row0, q, t),
        had_room(k, after),
        covers_where(q, t, e),
        gives(j, k.s.named(), q, t),
        forall|p: means_as::Plan| #[trigger]
            says_plan(r, p) ==> (p matches means_as::Plan::Filter { input, condition } && says_plan(
                j,
                *input,
            ) && says(meets.formal(), condition)),
        super::frame::extends(k.s.named(), after.s.named()),
    ensures
        gives(r, after.s.named(), q, with_rows(t, then(t.may, where_rows(q, t, e)))),
{
    super::staged::lemma_more_named(j, k.s.named(), after.s.named(), q, t);
    reveal(gives);
    let more = with_rows(t, then(t.may, where_rows(q, t, e)));
    let named = after.s.named();
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(r, p) && runs(q, w, named) && stood(more, at) implies #[trigger] gives_so(
        q,
        more,
        w,
        p,
        at,
    ) by {
        super::frame::lemma_fewer_plans(k.s.named(), after.s.named(), w);
        if let means_as::Plan::Filter { input, condition } = p {
            assert(gives_so(q, t, w, *input, at.part(0)));
            if let Ok(rows) = table(w, *input, at.part(0)) {
                let of = bare_rows(rows);
                assert forall|i: int| 0 <= i < rows.len() implies comes_to(
                    w,
                    condition,
                    at.part(9).on(i as nat, (#[trigger] rows[i]).row),
                    test(at_row(q, t, of, i), e),
                ) by {
                    let here = at.part(9).on(i as nat, rows[i].row);
                    let one = at_row(q, t, of, i);
                    assert(of[i] == rows[i].row);
                    lemma_asked_at(k, row0, q, t, of, i);
                    assert(asks(one, w, here));
                    assert(holds(one, e));
                    assert(may_be(w, meets, here, test(one, e)));
                }
            }
            lemma_where_here(q, t, e, w, p, at);
        }
    }
}

/// Whether a walk reads the rows of a table.
pub(in crate::kql) open spec fn reads_table(k: Kql, row: Row, q: Asked, t: Tabled) -> bool {
    &&& q.rows == k.s.follows().says().rows
    &&& t.columns == known(row.columns@)
    &&& t.open == row.open
    &&& t.stored == Map::<Text, Text>::empty()
    &&& row.side is None
    &&& row.search is None
    &&& row.aggregates is None
    &&& row.stands is None
    &&& given_everywhere(k.given@, t.given, q, k.s.named())
    &&& at_hand(hand(k), unbound(q))
}

/// A later part of a walk, with a row of the same table, reads it still.
pub(in crate::kql) proof fn lemma_reads_on(
    k: Kql,
    mid: Kql,
    row: Row,
    next: Row,
    q: Asked,
    t: Tabled,
)
    requires
        reads_table(k, row, q, t),
        goes_with(unbound(q), k, mid),
        mid.given@ == k.given@,
        super::grouped::same_table(row, next),
    ensures
        reads_table(mid, next, q, t),
{
    super::frame::lemma_given_always_later(k.given@, t.given, q, k.s.named(), mid.s.named());
    assert(at_hand(hand(mid), unbound(q)));
}

/// A walk that went on still has its table at work.
pub(in crate::kql) proof fn lemma_at_work_on(k: Kql, after: Kql, table: Table, q: Asked, t: Tabled)
    requires
        at_work(k, table, q, t),
        goes_with(unbound(q), k, after),
    ensures
        at_work(after, table, q, t),
{
    lemma_knows_on(k, after, q);
    super::frame::lemma_given_always_later(k.given@, t.given, q, k.s.named(), after.s.named());
}

/// A meaning is asked of each of them.
pub(in crate::kql) proof fn lemma_asked_at(
    k: Kql,
    row: Row,
    q: Asked,
    t: Tabled,
    rows: Seq<Record>,
    i: int,
)
    requires
        reads_table(k, row, q, t),
        all_fit(q, t, rows),
        0 <= i < rows.len(),
    ensures
        asked(k, row, at_row(q, t, rows, i)),
        given_holds(k.given@, t.given, moment(at_row(q, t, rows, i), k.s.named())),
{
    lemma_given_here(k.given@, t.given, q, rows[i], k.s.named());
    assert(fits_row(q, t, rows[i]));
    lemma_fits(q, t, rows[i]);
    let one = at_row(q, t, rows, i);
    assert forall|name: Text| #[trigger]
        super::meaning::found(one.columns, name) == Some(Type::Str) && one.names.contains(
            name,
        ) implies !(opentide_semantics::value::one(
        opentide_semantics::value::column(
            opentide_semantics::value::Value::Map(one.row),
            super::meaning::kept_as(one.stored, name),
        ),
    ) is Missing) by {
        assert(super::meaning::found(on_row(q, t, rows[i]).columns, name) == Some(Type::Str));
    }
}

/// The walk of a covered condition goes on, whatever rows there are.
pub(in crate::kql) proof fn lemma_where_goes_on(
    k: Kql,
    row0: Row,
    after: Kql,
    row1: Row,
    e: Expr,
    meets: Predicate,
    q: Asked,
    w: World,
    t: Tabled,
)
    requires
        walks_test(k, row0, after, row1, e, meets),
        reads_table(k, row0, q, t),
        covers_where(q, t, e),
        sees(q, w),
    ensures
        goes_with(unbound(q), k, after),
        row1 == row0,
{
    let rows = choose|rows: Seq<Record>|
        rows.len() > 0 && all_fit(q, t, rows) && #[trigger] holds(at_row(q, t, rows, 0), e);
    let one = at_row(q, t, rows, 0);
    lemma_asked_at(k, row0, q, t, rows, 0);
    let here = Scope {
        row: one.row,
        of: Map::empty(),
        params: Map::empty(),
        elements: Map::empty(),
        site: Site { run: arbitrary(), way: Seq::empty() },
    };
    assert(asks(one, w, here));
}

// ------------------------------------------------------------------ what a stage promises
/// Whether each of the names that a table keeps for a `union` looks as one that a `union` gave.
pub(in crate::kql) open spec fn typed_split(split: Seq<(String, String)>) -> bool {
    forall|i: int| 0 <= i < split.len() ==> is_typed((#[trigger] split[i]).0@)
}

/// Whether a name looks as one that a `union` gives a column of several types. A column of the
/// query's with such a name is not told from one of those.
pub(in crate::kql) open spec fn is_typed(name: Text) -> bool {
    exists|ty: Type| #[trigger] looks_typed(name, ty)
}

/// Whether a name is one that a `union` may give a column of this type: "`a_long`", or with a
/// number where some table had that already, "`a_long1`".
pub(in crate::kql) open spec fn looks_typed(name: Text, ty: Type) -> bool {
    exists|of: Text, number: Option<nat>| name == #[trigger] typed_as(of, ty, number)
}

/// The name of a column for one of several types.
pub(in crate::kql) open spec fn typed_as(of: Text, ty: Type, number: Option<nat>) -> Text {
    let plain = of + "_"@ + type_name(ty);
    match number {
        Some(n) => plain + number_text(n),
        None => plain,
    }
}

/// Whether the lowering reads a table as the meaning does: the same rows of the profile, the
/// same columns, none under another name and none that is there for a copy or an order alone.
/// Of the names that it keeps for a `union`, each looks as one that a `union` gave.
pub(in crate::kql) open spec fn at_work(k: Kql, table: Table, q: Asked, t: Tabled) -> bool {
    &&& q.rows == k.s.follows().says().rows
    &&& t.columns == known(table.columns@)
    &&& t.open == table.open
    &&& t.stored == Map::<Text, Text>::empty()
    &&& table.copies.keeps_none()
    &&& table.order@.len() == 0
    &&& typed_split(table.split@)
    &&& all_apart(k.s.named())
    &&& given_everywhere(k.given@, t.given, q, k.s.named())
    &&& knows(k, q)
}

/// Whether each plan with a name has one of its own, and none has that of the query's.
pub(in crate::kql) open spec fn all_apart(named: Seq<(Text, formal::Json)>) -> bool {
    &&& !is_named(named, "main"@)
    &&& forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
}

/// A plan gives what it did when more plans have names.
pub(in crate::kql) proof fn lemma_more_named(
    j: formal::Json,
    was: Seq<(Text, formal::Json)>,
    is: Seq<(Text, formal::Json)>,
    q: Asked,
    t: Tabled,
)
    requires
        gives(j, was, q, t),
        extends(was, is),
    ensures
        gives(j, is, q, t),
{
    reveal(gives);
    assert forall|w: World, p: means_as::Plan, at: Scope|
        says_plan(j, p) && runs(q, w, is) && stood(t, at) implies #[trigger] gives_so(
        q,
        t,
        w,
        p,
        at,
    ) by {
        assert(runs(q, w, was)) by {
            assert forall|i: int| 0 <= i < was.len() implies w.module.plans.contains_key(
                (#[trigger] was[i]).0,
            ) && says_plan(was[i].1, w.module.plans[was[i].0]) by {
                assert(is[i] == was[i]);
            }
            lemma_said(was, w);
        }
    }
}

/// The same while not too much was made: past that the query is one box.
pub(in crate::kql) open spec fn works(k: Kql, table: Table, q: Asked, t: Tabled) -> bool {
    k.work >= super::MOST_WORK || at_work(k, table, q, t)
}

/// Whether the lowering goes on by what it went by, with what it had of its limits' marks.
pub(in crate::kql) open spec fn moves_on(before: Kql, after: Kql) -> bool {
    &&& after.s.follows() == before.s.follows()
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.work >= before.work
    &&& after.given@ == before.given@
    &&& extends(before.s.named(), after.s.named())
}

/// Whether a table's plan gives what the meaning allows of it.
pub(in crate::kql) open spec fn stands(k: Kql, table: Table, q: Asked, t: Tabled) -> bool {
    gives(table.plan.formal(), k.s.named(), q, t)
}

/// Whether the plans with a name that a walk made read no parameter: where a table stands in a
/// place with parameters, a plan that has a name is read outside of them.
pub(in crate::kql) open spec fn may_name(before: Kql, after: Kql, t: Tabled) -> bool {
    t.beside is None || after.s.named() == before.s.named()
}

/// What is said of a step from one table to another: where the meaning is of `t` before it
/// and of `u` after it. A part that was too large for a module is a box of no known type, so
/// nothing is said of the columns then; but its mark stays.
pub(in crate::kql) open spec fn carries(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
) -> bool {
    &&& after.s.large().len() >= before.s.large().len()
    &&& after.s.large().len() == before.s.large().len() ==> {
        &&& moves_on(before, after)
        &&& works(after, to, q, u)
        &&& had_room(before, after) && stands(before, from, q, t) && may_name(before, after, t)
            ==> stands(after, to, q, u)
    }
}

/// What a stage makes of a table: the rows that [`step`] allows, with the columns that
/// [`shape_step`] says. A pipeline has them so. A `sort` that is covered is left out, so the
/// rows stay as they were: that these are what the meaning allows, in another order, is said
/// of the whole pipeline ([`super::sorted`]). Only that they are sorted is said here, so that
/// no later stage takes them for rows in no order.
pub(in crate::kql) open spec fn after_stage(q: Asked, t: Tabled, of: Stage) -> Tabled {
    if of.is is Sort {
        Tabled { sorted: true, ..t }
    } else {
        let shape = shape_step(q, t, of);
        Tabled { columns: shape.columns, open: shape.open, stored: shape.stored, ..step(q, t, of) }
    }
}

/// Whether the proof covers an `mv-expand`: of lists each under a name of its own, and of the
/// expand under the name that its number gets ([`placed`]).
pub(in crate::kql) open spec fn covers_expansion(q: Asked, t: Tabled, x: Expand) -> bool {
    names_once(t.columns, x) && !hides_told(q.told, t.open, x) && {
        let y = placed(t, x, true);
        (covers_expand(q, t, y) && none_cast(y)) || covers_kept(q, t, y) || covers_computed(q, t, y)
    }
}

/// Whether it covers an `mv-apply` whose pipeline makes its rows anew: each stage of it over what
/// the ones before it make of each row that the table may have.
pub(in crate::kql) open spec fn covers_applied_anew(q: Asked, t: Tabled, s: Stage) -> bool
    decreases s, 1nat,
{
    covers_apart(q, t, s) && covers_passed(q, t, s)
}

/// Whether each stage of the pipeline is covered over each row that is passed to it.
pub(in crate::kql) open spec fn covers_passed(q: Asked, t: Tabled, s: Stage) -> bool
    decreases s, 0nat,
{
    s.is matches Does::Apply(x, of, _) && forall|
        cols: Seq<(String, Type)>,
        row: Record,
        params: Map<Text, Value>,
        i: int,
    |
        #![trigger is_passed(q, t, s, cols, row, params), of@[i]]
        is_passed(q, t, s, cols, row, params) && 0 <= i < of@.len() ==> covers_stage(
            q,
            after_stages(q, expanded(q, one_of(t, cols, row, params), expansion(s)), of@, i as nat),
            of@[i],
        )
}

/// Whether the proof covers a stage, of this table.
pub(in crate::kql) open spec fn covers_stage(q: Asked, t: Tabled, of: Stage) -> bool
    decreases of, 2nat,
{
    match of.is {
        Does::Summarize(aggs, keys) => covers_groups(q, t, keys@, aggs@) || covers_picked(
            q,
            t,
            keys@,
            aggs@,
        ) || covers_beside(q, t, keys@, aggs@) || covers_alone(q, t, keys@, aggs@) || covers_around(
            q,
            t,
            keys@,
            aggs@,
        ),
        Does::Where(Some(e)) => covers_where(q, t, e),
        Does::Search(exact, Some(e), called) => super::found_alone::covers_searched(
            q,
            t,
            exact,
            e,
            called,
        ),
        Does::Extend(items) => covers_extend(q, t, items@) || covers_rewrite(q, t, items@),
        Does::Project(items) => covers_project(q, t, items@),
        Does::Fewer(keep, of) => covers_fewer(t, of@, keep),
        Does::Rename(pairs) => covers_rename(q, t, pairs@),
        Does::Count(name) => covers_count(name@),
        Does::Distinct(star, items) => covers_distinct(q, t, star, items@),
        Does::Sort(_) => !order_is_read(q.names) && can_sort(q, t, of),
        Does::Take(word, n) => covers_take(t, word@, n),
        Does::Top(n, by) => !order_is_read(q.names) && covers_top(q, t, n, by@),
        Does::Parse(p) => covers_parse(q, t, p),
        Does::ParseKv(given) => covers_keyed(q, t, columns_of(given@)),
        Does::Serialize | Does::Render => true,
        Does::Reorder(of, _) => super::narrowed::are_there(t.columns, of@),
        Does::As(_, number) => number is None,
        Does::Union(u) => t.given == q.given && t.beside is None && covers_union(
            outside(q),
            Some(t),
            u,
        ),
        Does::Join(j) => t.given == q.given && t.beside is None && covers_join(outside(q), t, j),
        Does::Expand(x) => covers_expansion(q, t, x),
        Does::Apply(_, stages, _) => !reads_beyond_row(q.names, stages@) && (covers_applied(
            q,
            t,
            of,
        ) || covers_applied_anew(q, t, of)),
        _ => false,
    }
}

/// What a stage's walk promises.
pub(in crate::kql) open spec fn walks_stage(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_stage(q, t, of) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, of),
        )
}

/// The same where the lowering knows whether something of the query may read the order of the
/// rows: what it leaves out for that is covered for such a query alone.
#[verifier::opaque]
pub(in crate::kql) open spec fn walks_stage_by(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered
            == order_is_read(q.names) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_stage(q, t, of),
        )
}

/// The same of `where` alone.
pub(in crate::kql) open spec fn walks_where(
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    e: Expr,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(before, from, q, t), sees(q, w)]
        at_work(before, from, q, t) && sees(q, w) && covers_where(q, t, e) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            with_rows(t, then(t.may, where_rows(q, t, e))),
        )
}

/// What the first `n` of some stages make of a table.
pub(in crate::kql) open spec fn after_stages(q: Asked, t: Tabled, of: Seq<Stage>, n: nat) -> Tabled
    decreases n,
{
    if 0 < n <= of.len() {
        after_stage(q, after_stages(q, t, of, (n - 1) as nat), of[n - 1])
    } else {
        t
    }
}

/// Whether the proof covers the first `n` of some stages, each of what comes before it.
pub(in crate::kql) open spec fn covers_stages(q: Asked, t: Tabled, of: Seq<Stage>, n: nat) -> bool {
    forall|i: int|
        0 <= i < n && i < of.len() ==> covers_stage(
            q,
            after_stages(q, t, of, i as nat),
            #[trigger] of[i],
        )
}

/// What the walk of the first `n` of some stages promises.
pub(in crate::kql) open spec fn walks_first(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
) -> bool {
    forall|q: Asked, w: World, t: Tabled|
        #![trigger works(before, from, q, t), sees(q, w)]
        works(before, from, q, t) && sees(q, w) && covers_stages(q, t, of, n) && ordered
            == order_is_read(q.names) ==> carries(
            before,
            from,
            after,
            to,
            q,
            t,
            after_stages(q, t, of, n),
        )
}

/// What the walk of all of them does.
pub(in crate::kql) open spec fn walks_stages(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
) -> bool {
    walks_first(ordered, before, from, after, to, of, of.len())
}

// ------------------------------------------------------------------ the steps of the walk
/// What the lowering of `where` makes is a filter by its condition, of the table it had.
pub(in crate::kql) proof fn lemma_filtered(
    k: Kql,
    from: Table,
    row0: Row,
    after: Kql,
    row1: Row,
    e: Expr,
    meets: Predicate,
    made: Plan,
    to: Table,
)
    requires
        walks_test(k, row0, after, row1, e, meets),
        row0.columns@ == from.columns@,
        row0.open == from.open,
        row0.side is None,
        row0.search is None,
        row0.aggregates is None,
        row0.stands is None,
        row0.windows matches Some(none) && none@.len() == 0,
        row1 == row0 ==> to == (Table { plan: made, ..from }),
        row1 == row0 ==> forall|p: means_as::Plan| #[trigger]
            says_plan(made.formal(), p) ==> (p matches means_as::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(meets.formal(), condition)),
    ensures
        walks_where(k, from, after, to, e),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_where(q, t, e) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        with_rows(t, then(t.may, where_rows(q, t, e))),
    ) by {
        super::sourced::lemma_at_hand(k, q);
        assert(reads_table(k, row0, q, t));
        lemma_where_goes_on(k, row0, after, row1, e, meets, q, w, t);
        lemma_at_work_on(k, after, from, q, t);
        if had_room(k, after) && stands(k, from, q, t) {
            lemma_where(k, row0, after, row1, e, meets, from.plan.formal(), made.formal(), q, t);
        }
    }
}

/// `where` as a stage. Kusto refuses one without a condition, so any rows are allowed there.
pub(in crate::kql) proof fn lemma_where_stage(k: Kql, from: Table, after: Kql, to: Table, of: Stage)
    requires
        of.is matches Does::Where(e) && match e {
            Some(e) => walks_where(k, from, after, to, e),
            None => to == from && after == k,
        },
    ensures
        walks_stage(k, from, after, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stage(q, t, of),
    ) by {
        if of.is matches Does::Where(None) {
            if stands(k, from, q, t) {
                lemma_wider_table(from.plan.formal(), k.s.named(), q, t, refused_table(t));
            }
        }
    }
}

/// What is walked is walked whether or not the order of the rows is read.
pub(in crate::kql) proof fn lemma_walked(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        walks_stage(k, from, after, to, of),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
}

/// `extend`, `project` and `parse` as stages.
pub(in crate::kql) proof fn lemma_items_stage(k: Kql, from: Table, after: Kql, to: Table, of: Stage)
    requires
        match of.is {
            Does::Extend(items) => walks_extend(k, from, after, to, items@),
            Does::Project(items) => walks_project(k, from, after, to, items@),
            Does::Parse(p) => walks_parse(k, from, after, to, p),
            Does::ParseKv(given) => walks_keyed(k, from, after, to, given@),
            _ => false,
        },
    ensures
        walks_stage(k, from, after, to, of),
{
}

/// An `extend` of items that may be the columns that they are given to. Where none of them may be,
/// the other walk is the one that is covered, and this says the same.
pub(in crate::kql) proof fn lemma_rewrite_stage(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        of.is matches Does::Extend(items) && walks_rewrite(k, from, after, to, items@),
    ensures
        walks_stage(k, from, after, to, of),
{
    if let Does::Extend(items) = of.is {
        assert forall|q: Asked, t: Tabled| #[trigger]
            covers_extend(q, t, items@) implies covers_rewrite(q, t, items@) by {
            super::rewritten::lemma_covers_both(q, t, items@);
        }
    }
}

/// Whether a name is this one, or this one with a number after it: the names among which that of
/// an `mv-expand`'s number is found.
pub(in crate::kql) open spec fn numbers_on(of: Text, name: Text) -> bool {
    of.is_prefix_of(name) && forall|i: int|
        of.len() <= i < name.len() ==> '0' <= #[trigger] name[i] <= '9'
}

/// Whether the number of an `mv-expand` may meet a column that nobody lists: where the table may
/// have others than are known, one that the query reads before. With a number after it the name
/// may also be the one that the stage gives, which the lowering takes it for, so nothing is claimed
/// of that either.
pub(in crate::kql) open spec fn hides_told(told: Set<Text>, open: bool, x: Expand) -> bool {
    open && (x.index matches Some(index) && exists|name: Text| #[trigger]
        told.contains(name) && numbers_on(index@, name))
}

/// Of an `mv-expand` with such a number nothing is claimed.
pub(in crate::kql) proof fn lemma_open_number(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        of.is matches Does::Expand(x) && hides_told(names_of_query(*k.told), from.open, x),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
}

/// Whether nothing is said of a stage: it is not covered of this table, or of no query of
/// which the lowering found this of its order.
pub(in crate::kql) open spec fn is_open(ordered: bool, from: Table, of: Stage) -> bool {
    match of.is {
        Does::Extend(items) => !all_given(items@),
        Does::Project(items) => !all_own(items@),
        Does::Search(_, Some(asks), called) => !(text_alone(asks) matches Some(s) && lone_word(s))
            || called is Unsaid || !is_told_row(known(from.columns@), from.open),
        Does::Fewer(_, of) => by_pattern(of@),
        Does::Reorder(of, _) => !super::narrowed::are_there(known(from.columns@), of@),
        Does::Rename(pairs) => !renames(from.columns@, pairs@),
        Does::Sort(_) => ordered,
        Does::Top(_, by) => ordered || from.order@.len() > 0 || !has_keys(by@),
        Does::As(_, number) => number is Some,
        Does::Distinct(star, items) => !lists_columns(
            known(from.columns@),
            from.open,
            star,
            items@,
        ),
        Does::Summarize(aggs, keys) => !tells_groups(keys@, aggs@) && !takes_around(keys@, aggs@)
            && !(picks_rows(keys@, aggs@) && can_pick(
            from.open,
            known(from.columns@),
            picked_by(keys@, aggs@),
            shown_of(aggs@),
        )) && !(picks_alone(keys@, aggs@) && can_pick(
            from.open,
            known(from.columns@),
            picked_by(keys@, aggs@),
            shown_of(aggs@),
        )) && !(picks_beside(keys@, aggs@) && can_pick_beside(
            from.open,
            known(from.columns@),
            keys@,
            aggs@,
        )),
        // Nor is one of computed lists where a column is called as one that a list is set in.
        Does::Expand(x) => !are_plain_lists(known(from.columns@), x) && !are_kept(
            known(from.columns@),
            x,
        ) && !(are_computed(known(from.columns@), x) && forall|k: int|
            0 <= k < x.lists@.len() ==> !has_column(
                known(from.columns@),
                #[trigger] hides_as(x, k),
            )),
        Does::Where(_)
        | Does::Serialize
        | Does::Render
        | Does::Count(_)
        | Does::Parse(_)
        | Does::ParseKv(_)
        | Does::Union(_)
        | Does::Join(_)
        | Does::Take(..)
        | Does::Apply(..) => false,
        _ => true,
    }
}

/// Items that are not all new ones, or not all their own, are not covered.
proof fn lemma_open_items(q: Asked, t: Tabled, items: Seq<Item>)
    ensures
        covers_extend(q, t, items) ==> all_given(items),
        covers_rewrite(q, t, items) ==> all_given(items),
        covers_project(q, t, items) ==> all_own(items),
{
    if all_new(items) {
        super::extended::lemma_new_is_given(items);
    }
}

/// Lists that the lowering does not take for columns or for computed ones are not covered,
/// under whatever name their number goes.
proof fn lemma_open_expand(q: Asked, t: Tabled, x: Expand)
    requires
        names_once(t.columns, x),
    ensures
        ({
            let y = placed(t, x, true);
            &&& covers_expand(q, t, y) && none_cast(y) ==> are_plain_lists(t.columns, x)
            &&& covers_kept(q, t, y) ==> are_kept(t.columns, x)
            &&& covers_computed(q, t, y) ==> are_computed(t.columns, x) && forall|k: int|
                0 <= k < x.lists@.len() ==> !has_column(t.columns, #[trigger] hides_as(x, k))
        }),
{
    let y = placed(t, x, true);
    assert(y.lists == x.lists && y.limit == x.limit);
    if covers_expand(q, t, y) {
        assert(some_lists(t.columns, x, x.lists@.len())) by {
            assert(some_lists(t.columns, y, y.lists@.len()));
        }
    }
    if covers_kept(q, t, y) {
        assert(some_lists(t.columns, x, x.lists@.len())) by {
            assert(some_lists(t.columns, y, y.lists@.len()));
        }
        assert(y.later == x.later);
        assert forall|k: int| 0 <= k < x.lists@.len() implies hides_as(y, k) == #[trigger] hides_as(
            x,
            k,
        ) by {}
        assert(are_kept(t.columns, x));
    }
    if covers_computed(q, t, y) {
        assert(some_computed(t.columns, x, x.lists@.len())) by {
            assert(some_computed(t.columns, y, y.lists@.len()));
        }
        assert(lists_apart(t, y));
        assert forall|k: int| 0 <= k < x.lists@.len() implies !has_column(
            t.columns,
            #[trigger] hides_as(x, k),
        ) by {
            assert(hides_as(y, k) == hides_as(x, k));
        }
    }
}

/// Such a stage is not covered.
proof fn lemma_is_open(ordered: bool, q: Asked, t: Tabled, from: Table, of: Stage)
    requires
        is_open(ordered, from, of),
        t.columns == known(from.columns@),
        t.open == from.open,
        from.order@.len() == 0,
        ordered == order_is_read(q.names),
    ensures
        !covers_stage(q, t, of),
{
    match of.is {
        Does::Extend(items) => lemma_open_items(q, t, items@),
        Does::Project(items) => lemma_open_items(q, t, items@),
        Does::Rename(pairs) => lemma_refused(from.columns@, pairs@),
        Does::Expand(x) => if names_once(t.columns, x) {
            lemma_open_expand(q, t, x);
        },
        Does::Summarize(aggs, keys) => {
            if forall|i: int|
                0 <= i < t.columns.len() ==> crate::esql::value::doubled(
                    (#[trigger] t.columns[i]).0,
                ) == t.columns[i].0 {
                super::picked::lemma_as_they_are(t.columns);
            }
        },
        _ => {},
    }
}

/// Of such a stage nothing is claimed.
pub(in crate::kql) proof fn lemma_open(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        is_open(ordered, from, of),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        lemma_is_open(ordered, q, t, from, of);
    }
}

/// A plan gives the same of a table that is said to be sorted.
proof fn lemma_told_sorted(j: formal::Json, named: Seq<(Text, formal::Json)>, q: Asked, t: Tabled)
    ensures
        gives(j, named, q, Tabled { sorted: true, ..t }) == gives(j, named, q, t),
{
    reveal(gives);
    let u = Tabled { sorted: true, ..t };
    assert forall|w: World, p: means_as::Plan, at: Scope|
        #![trigger gives_so(q, u, w, p, at)]
        #![trigger gives_so(q, t, w, p, at)]
        gives_so(q, u, w, p, at) == gives_so(q, t, w, p, at) by {
        if let Ok(rows) = table(w, p, at) {
            let bare = bare_rows(rows);
            assert forall|i: int| 0 <= i < bare.len() implies fits_row(q, u, #[trigger] bare[i])
                == fits_row(q, t, bare[i]) by {}
            assert(all_fit(q, u, bare) == all_fit(q, t, bare));
        }
    }
    if gives(j, named, q, t) {
        assert forall|w: World, p: means_as::Plan, at: Scope|
            says_plan(j, p) && runs(q, w, named) && stood(u, at) implies #[trigger] gives_so(
            q,
            u,
            w,
            p,
            at,
        ) by {
            assert(gives_so(q, t, w, p, at));
        }
    }
    if gives(j, named, q, u) {
        assert forall|w: World, p: means_as::Plan, at: Scope|
            says_plan(j, p) && runs(q, w, named) && stood(t, at) implies #[trigger] gives_so(
            q,
            t,
            w,
            p,
            at,
        ) by {
            assert(gives_so(q, u, w, p, at));
        }
    }
}

/// A stage that changes no row and is left out.
pub(in crate::kql) proof fn lemma_same_rows(k: Kql, table: Table, after: Kql, of: Stage)
    requires
        of.is is Serialize || of.is is Render || (of.is matches Does::As(_, number)
            && number is None) || of.is is Sort,
        goes_on(k, after),
    ensures
        walks_stage(k, table, after, table, of),
{
    assert forall|q: Asked, t: Tabled| #[trigger] at_work(k, table, q, t) implies at_work(
        after,
        table,
        q,
        t,
    ) && (stands(k, table, q, t) ==> stands(after, table, q, t)) by {
        lemma_at_work_on(k, after, table, q, t);
        if stands(k, table, q, t) {
            lemma_more_named(table.plan.formal(), k.s.named(), after.s.named(), q, t);
        }
    }
    // That the rows are sorted is nothing that a plan gives.
    assert forall|q: Asked, t: Tabled| #[trigger] at_work(after, table, q, t) implies at_work(
        after,
        table,
        q,
        Tabled { sorted: true, ..t },
    ) && (stands(after, table, q, t) ==> stands(after, table, q, Tabled { sorted: true, ..t })) by {
        lemma_told_sorted(table.plan.formal(), after.s.named(), q, t);
    }
}

/// A stage's plan with its place, or a reference to it, gives what the plan does.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_eased(
    ordered: bool,
    k: Kql,
    given: Table,
    before: Table,
    done: Kql,
    bare: Table,
    placed: Plan,
    after: Kql,
    to: Table,
    of: Stage,
)
    requires
        given.copies.keeps_none() ==> before.plan == given.plan && before.columns == given.columns
            && before.open == given.open && before.copies.keeps_none() && before.order
            == given.order && before.split == given.split,
        walks_stage_by(ordered, k, before, done, bare, of),
        dressed(placed.formal(), bare.plan.formal()),
        to.columns == bare.columns,
        to.open == bare.open,
        to.copies == bare.copies,
        to.order == bare.order,
        typed_split(bare.split@) ==> typed_split(to.split@),
        done.s.follows() == after.s.follows(),
        after.s.large().len() >= done.s.large().len(),
        after.work >= done.work,
        reads_alike(done, after),
        to.plan == placed && after.s.named() == done.s.named() || exists|name: Text|
            !is_named(done.s.named(), name) && name != "main"@ && after.s.named()
                == done.s.named().push((name, placed.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
    ensures
        walks_stage_by(ordered, k, given, after, to, of),
{
    hide(covers_stage);
    hide(after_stage);
    hide(carries);
    hide(stands);
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, given, q, t), sees(q, w)]
        at_work(k, given, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, given, after, to, q, t, after_stage(q, t, of)) by {
        assert(at_work(k, before, q, t));
        lemma_stage_beside(q, t, of);
        lemma_eased_at(
            k,
            given,
            before,
            done,
            bare,
            placed,
            after,
            to,
            q,
            t,
            after_stage(q, t, of),
        );
    }
}

/// The same at one table.
pub(in crate::kql) proof fn lemma_eased_at(
    k: Kql,
    given: Table,
    before: Table,
    done: Kql,
    bare: Table,
    placed: Plan,
    after: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        given.copies.keeps_none() ==> before.plan == given.plan && before.columns == given.columns
            && before.open == given.open && before.copies.keeps_none() && before.order
            == given.order && before.split == given.split,
        at_work(k, given, q, t),
        carries(k, before, done, bare, q, t, u),
        dressed(placed.formal(), bare.plan.formal()),
        u.beside is None || u.beside == t.beside,
        to.columns == bare.columns,
        to.open == bare.open,
        to.copies == bare.copies,
        to.order == bare.order,
        typed_split(bare.split@) ==> typed_split(to.split@),
        done.s.follows() == after.s.follows(),
        after.s.large().len() >= done.s.large().len(),
        after.work >= done.work,
        reads_alike(done, after),
        to.plan == placed && after.s.named() == done.s.named() || exists|name: Text|
            !is_named(done.s.named(), name) && name != "main"@ && after.s.named()
                == done.s.named().push((name, placed.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
    ensures
        carries(k, given, after, to, q, t, u),
{
    assert(at_work(k, before, q, t));
    assert(carries(k, before, done, bare, q, t, u));
    if done.work < super::MOST_WORK && done.s.large().len() == k.s.large().len() {
        assert(at_work(done, bare, q, u));
        assert(extends(done.s.named(), after.s.named()));
        lemma_knows_on(done, after, q);
        super::frame::lemma_given_always_later(
            done.given@,
            u.given,
            q,
            done.s.named(),
            after.s.named(),
        );
        if after.s.named() != done.s.named() {
            assert(after.s.named().last().0 != "main"@);
            assert forall|i: int| 0 <= i < after.s.named().len() implies (
            #[trigger] after.s.named()[i]).0 != "main"@ by {
                if i < done.s.named().len() {
                    assert(after.s.named()[i] == done.s.named()[i]);
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < after.s.named().len() implies (
            #[trigger] after.s.named()[i]).0 != (#[trigger] after.s.named()[j]).0 by {
                assert(after.s.named()[i] == done.s.named()[i]);
                if j < done.s.named().len() {
                    assert(after.s.named()[j] == done.s.named()[j]);
                }
            }
        }
    }
    if had_room(k, after) && stands(k, given, q, t) && may_name(k, after, t) {
        assert(had_room(k, done));
        if t.beside is Some {
            assert(extends(k.s.named(), done.s.named()));
            assert(done.s.named().len() == after.s.named().len());
            assert(done.s.named() =~= k.s.named());
        }
        assert(may_name(k, done, t));
        assert(stands(done, bare, q, u));
        lemma_placed_plan(placed.formal(), bare.plan.formal(), done.s.named(), q, u);
        if !(to.plan == placed && after.s.named() == done.s.named()) {
            let name = choose|name: Text|
                !is_named(done.s.named(), name) && name != "main"@ && after.s.named()
                    == done.s.named().push((name, placed.formal())) && #[trigger] refers(
                    to.plan.formal(),
                    name,
                );
            lemma_named_plan(to.plan.formal(), placed.formal(), name, done.s.named(), q, u);
        }
    }
}

/// A stage that is walked with no mark of a part too large, and has the earlier marks back.
pub(in crate::kql) proof fn lemma_marks_back(
    ordered: bool,
    k: Kql,
    clean: Kql,
    from: Table,
    done: Kql,
    to: Table,
    after: Kql,
    of: Stage,
)
    requires
        clean.work == k.work,
        clean.s.follows() == k.s.follows(),
        clean.s.named() == k.s.named(),
        clean.s.large().len() == 0,
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == k.s.large() + done.s.large(),
        reads_alike(k, clean),
        reads_alike(done, after),
        walks_stage_by(ordered, clean, from, done, to, of),
    ensures
        walks_stage_by(ordered, k, from, after, to, of),
{
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger at_work(k, from, q, t), sees(q, w)]
        at_work(k, from, q, t) && sees(q, w) && covers_stage(q, t, of) && ordered == order_is_read(
            q.names,
        ) implies carries(k, from, after, to, q, t, after_stage(q, t, of)) by {
        lemma_knows_on(k, clean, q);
        assert(at_work(clean, from, q, t));
        if done.work < super::MOST_WORK && done.s.large().len() == 0 {
            lemma_knows_on(done, after, q);
        }
        assert(carries(clean, from, done, to, q, t, after_stage(q, t, of)));
    }
}

/// No stage makes nothing.
pub(in crate::kql) proof fn lemma_no_stage(ordered: bool, k: Kql, table: Table, of: Seq<Stage>)
    ensures
        walks_first(ordered, k, table, k, table, of, 0),
{
}

/// A `summarize` gives its table in the same place as the one before it.
pub(in crate::kql) proof fn lemma_summary_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
    ensures
        after_stage(q, t, s).beside == t.beside,
{
    hide(shape_step);
    assert(super::meaning::tables::grouped::summarized(q, t, s).beside == t.beside);
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_distinct_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Distinct,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    assert(super::meaning::tables::distinct(q, t, s).beside == t.beside);
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_items_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Project || s.is is Extend,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    assert(super::meaning::tables::projected(q, t, s).beside == t.beside);
    assert(super::meaning::tables::extended(q, t, s).beside == t.beside);
}

/// What a function's body gives is in any place.
#[verifier::spinoff_prover]
proof fn lemma_invoked_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Invoke,
    ensures
        super::meaning::tables::invoked(q, t, s).beside is None || super::meaning::tables::invoked(
            q,
            t,
            s,
        ).beside == t.beside,
{
    if let Does::Invoke(c) = s.is {
        if let Stands::Let(l) = c.stands {
            if let Of::Function(f) = l.of {
                if f.takes@.len() > 0 && f.takes@[0].is_table {
                    if let Body::Table(b) = f.body {
                        let given = super::meaning::bound_call(
                            super::meaning::tables::after(q, t),
                            c,
                            f.takes@.len(),
                            1,
                        ).insert(f.takes@[0].number as nat, super::meaning::Bound::Table(t));
                        super::sourced::lemma_tabled_beside(Asked { given, ..outside(q) }, b);
                    }
                }
            }
        }
    }
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_invoke_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Invoke,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    lemma_invoked_beside(q, t, s);
    assert(step(q, t, s) == super::meaning::tables::invoked(q, t, s));
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_union_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Union,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    assert(super::meaning::tables::joined::union_stage(q, t, s).beside is None
        || super::meaning::tables::joined::union_stage(q, t, s).beside == t.beside);
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_join_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Join,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    assert(super::meaning::tables::joined::joined(q, t, s).beside == t.beside);
}

/// What a stage gives is in the place of the table before it, or in any: one kind of stage.
#[verifier::spinoff_prover]
proof fn lemma_groups_beside(q: Asked, t: Tabled, s: Stage)
    requires
        s.is is Summarize,
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
    assert(super::meaning::tables::grouped::summarized(q, t, s).beside == t.beside);
}

/// The same of the stages that no lemma of their own takes.
#[verifier::spinoff_prover]
proof fn lemma_other_beside(q: Asked, t: Tabled, s: Stage)
    requires
        !(s.is is Distinct) && !(s.is is Project) && !(s.is is Extend) && !(s.is is Invoke),
        !(s.is is Union) && !(s.is is Join) && !(s.is is Summarize),
    ensures
        step(q, t, s).beside is None || step(q, t, s).beside == t.beside,
{
}

/// A stage gives its table in the same place as the one before it, or in any.
pub(in crate::kql) proof fn lemma_stage_beside(q: Asked, t: Tabled, s: Stage)
    ensures
        after_stage(q, t, s).beside is None || after_stage(q, t, s).beside == t.beside,
{
    hide(shape_step);
    hide(step);
    match s.is {
        Does::Distinct(..) => lemma_distinct_beside(q, t, s),
        Does::Project(_) | Does::Extend(_) => lemma_items_beside(q, t, s),
        Does::Invoke(_) => lemma_invoke_beside(q, t, s),
        Does::Union(_) => lemma_union_beside(q, t, s),
        Does::Join(_) => lemma_join_beside(q, t, s),
        Does::Summarize(..) => lemma_groups_beside(q, t, s),
        _ => lemma_other_beside(q, t, s),
    }
}

/// So do some stages.
pub(in crate::kql) proof fn lemma_beside_on(q: Asked, t: Tabled, of: Seq<Stage>, n: nat)
    ensures
        after_stages(q, t, of, n).beside is None || after_stages(q, t, of, n).beside == t.beside,
    decreases n,
{
    hide(after_stage);
    if 0 < n <= of.len() {
        lemma_beside_on(q, t, of, (n - 1) as nat);
        lemma_stage_beside(q, after_stages(q, t, of, (n - 1) as nat), of[n - 1]);
    }
}

/// One step after another.
pub(in crate::kql) proof fn lemma_carries_on(
    k: Kql,
    from: Table,
    k1: Kql,
    mid: Table,
    k2: Kql,
    to: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
    v: Tabled,
)
    requires
        carries(k, from, k1, mid, q, t, u),
        carries(k1, mid, k2, to, q, u, v),
        k1.s.large().len() == k.s.large().len(),
        k2.s.large().len() == k1.s.large().len(),
        u.beside is None || u.beside == t.beside,
    ensures
        carries(k, from, k2, to, q, t, v),
{
    let (a, b, c) = (k.s.named(), k1.s.named(), k2.s.named());
    assert(extends(a, c)) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c[i] == a[i] by {
            assert(b[i] == a[i]);
        }
    }
    if t.beside is Some && a == c {
        assert(b =~= a);
    }
}

/// One stage after the first `n`.
pub(in crate::kql) proof fn lemma_one_stage(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
)
    requires
        n < of.len(),
        mid.work < super::MOST_WORK,
        after.s.large().len() >= mid.s.large().len(),
        walks_first(ordered, k, from, mid, between, of, n),
        walks_stage_by(ordered, mid, between, after, to, of[n as int]),
    ensures
        walks_first(ordered, k, from, after, to, of, n + 1),
{
    hide(after_stage);
    hide(covers_stage);
    hide(stands);
    hide(knows);
    hide(given_everywhere);
    reveal(walks_stage_by);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger works(k, from, q, t), sees(q, w)]
        works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, n + 1) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stages(q, t, of, n + 1),
    ) by {
        assert(covers_stages(q, t, of, n));
        let u = after_stages(q, t, of, n);
        assert(carries(k, from, mid, between, q, t, u));
        assert(covers_stage(q, u, of[n as int]));
        lemma_beside_on(q, t, of, n);
        if mid.s.large().len() == k.s.large().len() {
            assert(at_work(mid, between, q, u));
            let v = after_stage(q, u, of[n as int]);
            assert(carries(mid, between, after, to, q, u, v));
            if after.s.large().len() == mid.s.large().len() {
                lemma_carries_on(k, from, mid, between, after, to, q, t, u, v);
            }
        }
    }
}

/// Past the limit nothing more is made: the query is one box.
pub(in crate::kql) proof fn lemma_past_room(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
)
    requires
        n <= of.len(),
        after.work >= super::MOST_WORK,
        walks_first(ordered, k, from, after, to, of, n),
    ensures
        walks_stages(ordered, k, from, after, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger works(k, from, q, t), sees(q, w)]
        works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, of.len()) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stages(q, t, of, of.len()),
    ) by {
        assert(covers_stages(q, t, of, n));
        assert(carries(k, from, after, to, q, t, after_stages(q, t, of, n)));
    }
}

/// Whether a stage makes rows of a list that may be a copy of another column.
pub(in crate::kql) open spec fn makes_lists(of: Does) -> bool {
    match of {
        Does::Expand(x) => x.copied,
        Does::Apply(x, ..) => x.copied,
        Does::Listed(_) => true,
        _ => false,
    }
}

/// Whether one of some stages is such a one.
#[verifier::opaque]
pub(in crate::kql) open spec fn expands(of: Seq<Stage>) -> bool {
    exists|i: int| 0 <= i < of.len() && makes_lists((#[trigger] of[i]).is)
}

pub(in crate::kql) proof fn lemma_expands(of: Seq<Stage>, i: int)
    requires
        0 <= i < of.len(),
        makes_lists(of[i].is),
    ensures
        expands(of),
{
    reveal(expands);
}

/// A stage that the lowering reads as one that makes rows of a list is not covered.
proof fn lemma_one_not_covered(q: Asked, t: Tabled, s: Stage)
    requires
        makes_lists(s.is),
    ensures
        !covers_stage(q, t, s),
{
    reveal(covers_applied_in_place);
}

/// Of a pipeline with such a stage nothing is covered yet.
pub(in crate::kql) proof fn lemma_not_covered(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
)
    requires
        expands(of),
    ensures
        walks_stages(ordered, k, from, after, to, of),
{
    reveal(expands);
    let i = choose|i: int| 0 <= i < of.len() && makes_lists((#[trigger] of[i]).is);
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger works(k, from, q, t), sees(q, w)]
        works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, of.len()) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stages(q, t, of, of.len()),
    ) by {
        let u = after_stages(q, t, of, i as nat);
        assert(covers_stage(q, u, of[i]));
        lemma_one_not_covered(q, u, of[i]);
    }
}

/// What the loop over the stages keeps: the first `n` are walked, or one of all of them
/// makes rows of a list and nothing is said of any.
#[verifier::opaque]
pub(in crate::kql) open spec fn so_far(
    ordered: bool,
    before: Kql,
    from: Table,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
) -> bool {
    if lists {
        expands(of)
    } else {
        walks_first(ordered, before, from, after, to, of, n)
    }
}

pub(in crate::kql) proof fn lemma_begun(
    ordered: bool,
    k: Kql,
    table: Table,
    of: Seq<Stage>,
    lists: bool,
)
    requires
        lists ==> expands(of),
    ensures
        so_far(ordered, k, table, k, table, of, 0, lists),
{
    reveal(so_far);
    lemma_no_stage(ordered, k, table, of);
}

/// One stage more, with what was too large before it put back after it.
pub(in crate::kql) proof fn lemma_one_more(
    ordered: bool,
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    clean: Kql,
    done: Kql,
    after: Kql,
    to: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
)
    requires
        n < of.len(),
        so_far(ordered, k, from, mid, between, of, n, lists),
        mid.work < super::MOST_WORK,
        clean.work == mid.work,
        clean.s.follows() == mid.s.follows(),
        clean.s.named() == mid.s.named(),
        clean.s.large().len() == 0,
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == mid.s.large() + done.s.large(),
        reads_alike(mid, clean),
        reads_alike(done, after),
        !lists ==> walks_stage_by(ordered, clean, between, done, to, of[n as int]),
    ensures
        so_far(ordered, k, from, after, to, of, n + 1, lists),
{
    reveal(so_far);
    if !lists {
        lemma_marks_back(ordered, mid, clean, between, done, to, after, of[n as int]);
        lemma_one_stage(ordered, k, from, mid, between, after, to, of, n);
    }
}

/// Where the loop ends, for want of room or of stages.
pub(in crate::kql) proof fn lemma_ended(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    last: Table,
    to: Table,
    of: Seq<Stage>,
    n: nat,
    lists: bool,
)
    requires
        n <= of.len(),
        so_far(ordered, k, from, after, last, of, n, lists),
        n == of.len() || after.work >= super::MOST_WORK,
        last.copies.keeps_none() ==> to == last,
    ensures
        walks_stages(ordered, k, from, after, to, of),
{
    reveal(so_far);
    if lists {
        lemma_not_covered(ordered, k, from, after, to, of);
    } else {
        if n < of.len() {
            lemma_past_room(ordered, k, from, after, last, of, n);
        }
        lemma_all_stages(ordered, k, from, after, last, to, of);
    }
}

/// After the last stage no column is there for a copy alone.
pub(in crate::kql) proof fn lemma_all_stages(
    ordered: bool,
    k: Kql,
    from: Table,
    after: Kql,
    last: Table,
    to: Table,
    of: Seq<Stage>,
)
    requires
        walks_first(ordered, k, from, after, last, of, of.len()),
        last.copies.keeps_none() ==> to == last,
    ensures
        walks_stages(ordered, k, from, after, to, of),
{
    assert forall|q: Asked, w: World, t: Tabled|
        #![trigger works(k, from, q, t), sees(q, w)]
        works(k, from, q, t) && sees(q, w) && covers_stages(q, t, of, of.len()) && ordered
            == order_is_read(q.names) implies carries(
        k,
        from,
        after,
        to,
        q,
        t,
        after_stages(q, t, of, of.len()),
    ) by {
        assert(carries(k, from, after, last, q, t, after_stages(q, t, of, of.len())));
    }
}

/// An `as` whose name nothing reads is covered.
proof fn check_an_as_is_covered(q: Asked, t: Tabled, s: Stage)
    requires
        s.is matches Does::As(_, number) && number is None,
    ensures
        covers_stage(q, t, s),
        after_stage(q, t, s) == t,
{
}

} // verus!
