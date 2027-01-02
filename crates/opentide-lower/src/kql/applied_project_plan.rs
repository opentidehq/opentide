//! The plan of an `mv-apply` that ends in a `project` (#5243): a `map` that sets the items and
//! drops what goes ([`dropped`]). Its rows are those of the `map` that only sets the items,
//! without what goes, and so what [`lemma_projected_allows`] allows of `mv-apply`.
//!
//! Only ghost code: a normal build has none of it.
//!
//! Verus: pending #5243
use opentide_semantics::env::{Fate, Scope, Stop, Table as Tuples, Tuple, as_map, each_row};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means_as;
use opentide_semantics::value::{Record, Text, Value, in_order};
use vstd::prelude::*;

use super::Kql;
use super::applied_plan::{
    covers_adds, lemma_adds_beside, lemma_columns_alike, lemma_same_lists, lemma_shape_alike,
    lemma_shape_walked,
};
use super::applied_project::{
    adds_new, adds_of, beside_of, covers_applied_projected, dropped, given, lemma_names,
    lemma_projected_allows, lemma_projected_columns, lemma_projected_premises, lemma_same_start,
    projects, stays_of, touched,
};
use super::applied_rows::{lemma_applied_stages, lemma_parts, lemma_types, said_of};
use super::applied_where::{adds_only, covers_pipeline, is_added};
use super::computed::covers_computed;
use super::extended::{
    bared, beside_asked, covers_extend, item_name, sets_beside, sets_over, walks_beside,
    walks_extend, without_drop,
};
use super::frame::reads_alike;
use super::frame::{extends, had_room, known};
use super::meaning::tables::expanded::{
    applied, applied_columns, applied_stages, expanded, names_once, stages_of, sub_table,
    well_listed,
};
use super::meaning::tables::shapes::{shape_applied, shape_step};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::sourced::lemma_knows_on;
use super::spread::covers_expand;
use super::staged::{
    after_stage, after_stages, all_fit, at_work, bare_rows, carries, covers_stage, fits_row, gives,
    gives_so, lemma_eased_at, may_name, moves_on, runs, sees, stands, stood, walks_stage, works,
};
use super::tree::{Does, Expand, Item, Stage};
use super::types::{Table, Type};
use crate::cql::flow::maps::{lemma_replaces, lemma_sets, says_map};
use crate::esql::value::doubled;
use crate::form::Plan;
use crate::form::{Term, Value as _};
use crate::made::dressed;
use crate::made::nodes::{adds, is_node};
use crate::made::{each, each_pair, says_plan};
use crate::session::{is_named, refers};
use crate::told::applied::{lemma_filter_in_order, lemma_less_map, lemma_less_over, less};
use crate::told::rows::{lemma_map_each, mapped, set_fates, set_on};

verus! {

/// Each outcome of rows without the columns of these names.
pub(in crate::kql) open spec fn all_less(of: Fate<Tuples>, gone: spec_fn(Text) -> bool) -> Fate<
    Seq<Record>,
> {
    match of {
        Ok(rows) => Ok(bare_rows(rows).map_values(|r: Record| less(r, gone))),
        Err(stop) => Err(stop),
    }
}

proof fn lemma_each_less(
    n: nat,
    f: spec_fn(int) -> Fate<Tuples>,
    g: spec_fn(int) -> Fate<Tuples>,
    gone: spec_fn(Text) -> bool,
)
    requires
        forall|i: int| 0 <= i < n ==> bared(#[trigger] g(i)) == all_less(f(i), gone),
    ensures
        bared(each_row(n, g)) == all_less(each_row(n, f), gone),
    decreases n,
{
    let cut = |r: Record| less(r, gone);
    if n == 0 {
        assert(bare_rows(Seq::<Tuple>::empty()).map_values(cut) =~= Seq::empty());
        assert(bare_rows(Seq::<Tuple>::empty()) =~= Seq::empty());
    } else {
        let m = (n - 1) as nat;
        lemma_each_less(m, f, g, gone);
        assert(bared(g(m as int)) == all_less(f(m as int), gone));
        if let (Ok(a), Ok(b)) = (each_row(m, f), f(m as int)) {
            let c = each_row(m, g)->Ok_0;
            let d = g(m as int)->Ok_0;
            assert(bare_rows(c + d) =~= bare_rows(c) + bare_rows(d));
            assert(bare_rows(a + b).map_values(cut) =~= bare_rows(a).map_values(cut) + bare_rows(
                b,
            ).map_values(cut));
        }
    }
}

/// A `map` that drops names that it does not set gives the rows of the one that only sets,
/// without them.
pub(in crate::kql) proof fn lemma_dropping(
    w: World,
    p: means_as::Plan,
    p0: means_as::Plan,
    at: Scope,
    gone: spec_fn(Text) -> bool,
)
    requires
        p matches means_as::Plan::Map { input, set, keep, drop } && {
            &&& keep is None && drop.like.len() == 0
            &&& forall|n: Text| #[trigger] drop.names.contains(n) == gone(n)
            &&& forall|k: int| 0 <= k < set.len() ==> !gone((#[trigger] set[k]).0)
            &&& p0 matches means_as::Plan::Map {
                input: input0,
                set: set0,
                keep: keep0,
                drop: drop0,
            } && input0 == input && set0 == set && keep0 is None && drop0.like.len() == 0
                && drop0.names.len() == 0
            &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row)
        },
    ensures
        bared(table(w, p, at)) == all_less(table(w, p0, at), gone),
{
    lemma_map_each(w, p, at);
    lemma_map_each(w, p0, at);
    if let means_as::Plan::Map { input, set, keep, drop } = p {
        let drop0 = p0->Map_drop;
        if let Ok(rows) = table(w, *input, at.part(0)) {
            let f = |i: int|
                mapped(w, set, None, drop0, rows[i], at.part(9).on(i as nat, rows[i].row));
            let g = |i: int|
                mapped(w, set, None, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
            assert(table(w, p0, at) == each_row(rows.len(), f)) by {
                let h = |i: int|
                    mapped(
                        w,
                        set,
                        p0->Map_keep,
                        drop0,
                        rows[i],
                        at.part(9).on(i as nat, rows[i].row),
                    );
                assert(h =~= f);
            }
            assert(table(w, p, at) == each_row(rows.len(), g)) by {
                let h = |i: int|
                    mapped(w, set, keep, drop, rows[i], at.part(9).on(i as nat, rows[i].row));
                assert(h =~= g);
            }
            assert forall|i: int| 0 <= i < rows.len() implies bared(#[trigger] g(i)) == all_less(
                f(i),
                gone,
            ) by {
                let here = at.part(9).on(i as nat, rows[i].row);
                let row = rows[i].row;
                let fates = set_fates(w, set, here);
                if let Ok(values) = crate::told::outcomes::in_order(fates) {
                    lemma_row_dropped(row, set, drop, drop0, values, gone);
                    let (a, b) = (g(i)->Ok_0, f(i)->Ok_0);
                    assert(bare_rows(a) =~= bare_rows(b).map_values(|r: Record| less(r, gone)));
                }
            }
            lemma_each_less(rows.len(), f, g, gone);
        }
    }
}

proof fn lemma_row_dropped(
    row: Record,
    set: Seq<(Text, means_as::Term)>,
    drop: means_as::Naming,
    drop0: means_as::Naming,
    values: Seq<Value>,
    gone: spec_fn(Text) -> bool,
)
    requires
        in_order(row),
        drop.like.len() == 0,
        drop0.like.len() == 0,
        drop0.names.len() == 0,
        forall|n: Text| #[trigger] drop.names.contains(n) == gone(n),
        forall|k: int| 0 <= k < set.len() ==> !gone((#[trigger] set[k]).0),
    ensures
        set_on(row, set, None, drop, values) == less(set_on(row, set, None, drop0, values), gone),
{
    let put = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    let none = |n: Text| false;
    crate::told::applied::lemma_staying_dropped(row, drop);
    crate::told::applied::lemma_staying_dropped(row, drop0);
    assert((|n: Text| drop.names.contains(n)) =~= gone);
    assert((|n: Text| drop0.names.contains(n)) =~= none);
    assert(less(row, none) == row) by {
        lemma_all_stay_here(row, none);
    }
    lemma_less_over(row, put, gone);
    assert(less(put, gone) == put) by {
        assert forall|i: int| 0 <= i < put.len() implies !gone((#[trigger] put[i]).0) by {
            assert(put[i].0 == set[i].0);
        }
        lemma_all_stay_here(put, gone);
    }
}

/// A record of which no name goes stays.
proof fn lemma_all_stay_here(r: Record, gone: spec_fn(Text) -> bool)
    requires
        forall|i: int| 0 <= i < r.len() ==> !gone((#[trigger] r[i]).0),
    ensures
        less(r, gone) == r,
{
    let left = |c: (Text, Value)| !gone(c.0);
    assert forall|i: int| 0 <= i < r.len() implies left(#[trigger] r[i]) by {}
    crate::told::lemma_all_stay(r, left);
}

/// Of the columns whose names stay, a name is found as before.
pub(in crate::kql) proof fn lemma_found_stays(
    columns: Seq<(Text, Type)>,
    name: Text,
    gone: spec_fn(Text) -> bool,
)
    ensures
        found(columns.filter(stays_of(gone)), name) == if gone(name) {
            None
        } else {
            found(columns, name)
        },
    decreases columns.len(),
{
    let keep = stays_of(gone);
    reveal_with_fuel(Seq::filter, 2);
    if columns.len() > 0 {
        let head = seq![columns[0]];
        let rest = columns.drop_first();
        assert(columns =~= head + rest);
        Seq::filter_distributes_over_add(head, rest, keep);
        assert(head.drop_last() =~= Seq::empty());
        lemma_found_stays(rest, name, gone);
        let left = rest.filter(keep);
        if keep(columns[0]) {
            assert(head.filter(keep) =~= head);
            assert((head + left).drop_first() =~= left);
        } else {
            assert(head.last() == columns[0]);
            assert(head.filter(keep) =~= Seq::empty());
            assert(head.filter(keep) + left =~= left);
        }
    }
}

/// Stages that only add keep the names as the table stores them.
proof fn lemma_stored_stays(q: Asked, u: Tabled, of: Seq<Stage>, n: nat)
    requires
        n <= of.len(),
        forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).is is Where || of[i].is is Extend,
    ensures
        after_stages(q, u, of, n).stored == u.stored,
    decreases n,
{
    if 0 < n {
        lemma_stored_stays(q, u, of, (n - 1) as nat);
        assert(of[n - 1].is is Where || of[n - 1].is is Extend);
    }
}

/// Whether a table is another whose `map` also drops these names, where there are any.
pub(in crate::kql) open spec fn is_dropped(from: Table, to: Table, gone: Seq<String>) -> bool {
    &&& gone.len() == 0 ==> to.plan.formal() == from.plan.formal()
    &&& gone.len() > 0 ==> adds(from.plan.formal(), to.plan.formal(), seq![("drop"@, each(gone))])
    &&& known(to.columns@) == known(from.columns@).filter(stays_of(names_gone(gone)))
    &&& to.open == from.open
    &&& to.order == from.order
    &&& to.split == from.split
    &&& from.copies.keeps_none() ==> to.copies.keeps_none()
}

/// Whether a name is among these.
pub(in crate::kql) open spec fn names_gone(gone: Seq<String>) -> spec_fn(Text) -> bool {
    |n: Text| gone.map_values(|g: String| g@).contains(n)
}

/// The `map` that drops these names, or the one before it where there are none, is the `map` of
/// the items with them dropped.
#[verifier::spinoff_prover]
proof fn lemma_dropped_map(
    k: Kql,
    mid: Table,
    wide: Table,
    to: Table,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    q: Asked,
    c: Tabled,
    items: Seq<Item>,
    p: means_as::Plan,
)
    requires
        sets_beside(k, mid, wide, set, q, c, items),
        is_dropped(wide, to, gone),
        says_plan(to.plan.formal(), p),
    ensures
        says_map(p, mid.plan.formal(), set, None, gone.map_values(|g: String| g@)),
        sets_over(p, mid, set),
{
    let from = mid.plan.formal();
    let members = seq![("input"@, from), ("set"@, each_pair(set))];
    if gone.len() == 0 {
        lemma_sets(to.plan.formal(), from, set, p);
        assert(gone.map_values(|g: String| g@) =~= Seq::empty());
    } else {
        let all = seq![("input"@, from), ("set"@, each_pair(set)), ("drop"@, each(gone))];
        assert(members + seq![("drop"@, each(gone))] =~= all);
        assert(is_node(to.plan.formal(), "map"@, all));
        lemma_replaces(to.plan.formal(), from, set, gone, p);
    }
}

/// The `map` of the items with what goes dropped gives rows that `mv-apply` allows, over the
/// table that its stages of `where` and `extend` make.
#[verifier::spinoff_prover]
proof fn lemma_dropped_stands(
    k2: Kql,
    mid: Table,
    wide: Table,
    to: Table,
    set: Seq<(String, Term)>,
    gone: Seq<String>,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
    c: Tabled,
    e: Stage,
)
    requires
        covers_applied_projected(q, t, s),
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            &&& e == Stage { is: Does::Extend(of), at: stages@.last().at }
            &&& c == after_stages(q, expanded(q, t, s), adds, adds.len())
            &&& sets_beside(k2, mid, wide, set, q, c, of@)
            &&& forall|n: Text| #[trigger] names_gone(gone)(n) == dropped(t, x, adds, of@)(n)
        })),
        is_dropped(wide, to, gone),
    ensures
        gives(to.plan.formal(), k2.s.named(), q, applied(q, t, s)),
{
    hide(covers_applied_projected);
    reveal(gives);
    lemma_projected_premises(q, t, s);
    if let Does::Apply(x, stages, _) = s.is {
        let adds = adds_of(stages@);
        if let Does::Project(of) = stages@.last().is {
            let items = of@;
            let went = dropped(t, x, adds, items);
            lemma_projected_beside(q, t, s, c);
            assert(beside_of(q, t, s, adds, e) == after_stage(q, c, e)) by {
                lemma_same_start(q, expanded(q, t, s), adds.push(e), adds, adds.len());
                assert(adds.push(e)[adds.len() as int] == e);
            }
            assert forall|w1: World, p: means_as::Plan, at: Scope|
                says_plan(to.plan.formal(), p) && runs(q, w1, k2.s.named()) && stood(
                    applied(q, t, s),
                    at,
                ) implies #[trigger] gives_so(q, applied(q, t, s), w1, p, at) by {
                lemma_dropped_map(k2, mid, wide, to, set, gone, q, c, items, p);
                let p0 = without_drop(p);
                assert(gives_so(q, after_stage(q, c, e), w1, p0, at));
                if let means_as::Plan::Map { input, set: sets, keep, drop } = p {
                    assert forall|n: Text| #[trigger] drop.names.contains(n) == went(n) by {
                        assert(names_gone(gone)(n) == went(n));
                    }
                    assert forall|k: int| 0 <= k < sets.len() implies !went(
                        (#[trigger] sets[k]).0,
                    ) by {
                        assert(sets[k].0 == item_name(items[k]));
                        assert(given(items, sets[k].0));
                    }
                }
                lemma_projected_plan(q, t, s, w1, p, p0, at);
            }
        }
    }
}

/// What is covered has its items covered over the table that the stages make.
proof fn lemma_projected_covers(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_projected(q, t, s),
    ensures
        s.is matches Does::Apply(_, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            covers_extend(q, after_stages(q, expanded(q, t, s), adds, adds.len()), of@)
        })),
{
    hide(covers_pipeline);
    hide(covers_expand);
    hide(covers_computed);
    hide(covers_adds);
    hide(covers_extend);
}

/// Stages of `where` and of new names keep whether a table is open, and what it was given.
proof fn lemma_shape_stays(q: Asked, u: Tabled, of: Seq<Stage>, n: nat)
    requires
        n <= of.len(),
        adds_new(of),
    ensures
        after_stages(q, u, of, n).open == u.open,
        after_stages(q, u, of, n).given == u.given,
        after_stages(q, u, of, n).stored == u.stored,
    decreases n,
{
    if 0 < n {
        lemma_shape_stays(q, u, of, (n - 1) as nat);
        let before = after_stages(q, u, of, (n - 1) as nat);
        match of[n - 1].is {
            Does::Extend(items) => {
                lemma_names(before.columns, of[n - 1], items@);
            },
            _ => {
                assert(of[n - 1].is matches Does::Where(Some(_)));
            },
        }
    }
}

/// The table of `mv-apply` is open, and given, as the one that its stages make.
#[verifier::spinoff_prover]
proof fn lemma_projected_open(
    q: Asked,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
    e: Stage,
)
    requires
        projects(q, t, s, x, adds, items, p, e),
        !t.open,
    ensures
        applied(q, t, s).open == after_stages(q, expanded(q, t, s), adds, adds.len()).open,
        applied(q, t, s).given == after_stages(q, expanded(q, t, s), adds, adds.len()).given,
{
    let stages = adds.push(p);
    let all = adds.push(e);
    lemma_parts(q, t, s, x, all);
    let u = expanded(q, t, s);
    let start = sub_table(t, x, Seq::empty());
    assert(u == said_of(start, u.may));
    assert forall|j: int| 0 <= j < stages.len() implies !((#[trigger] stages[j]).is is Sort) by {
        if j < adds.len() {
            assert(stages[j] == adds[j]);
        }
    }
    lemma_applied_stages(q, start, s, stages.len());
    lemma_same_start(q, start, stages, adds, adds.len());
    assert(stages[adds.len() as int] == p);
    lemma_shape_stays(q, start, adds, adds.len());
    lemma_shape_stays(q, u, adds, adds.len());
}

/// The `map` that sets the items of the `project` and drops what goes gives rows that
/// `mv-apply` allows, where the one that only sets them gives what the stages and the items
/// beside allow.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_plan(
    q: Asked,
    t: Tabled,
    s: Stage,
    w: World,
    p: means_as::Plan,
    p0: means_as::Plan,
    at: Scope,
)
    requires
        covers_applied_projected(q, t, s),
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            let e = Stage { is: Does::Extend(of), at: stages@.last().at };
            let gone = dropped(t, x, adds, of@);
            &&& gives_so(q, beside_of(q, t, s, adds, e), w, p0, at)
            &&& p matches means_as::Plan::Map { input, set, keep, drop } && {
                &&& keep is None && drop.like.len() == 0
                &&& forall|n: Text| #[trigger] drop.names.contains(n) == gone(n)
                &&& forall|k: int| 0 <= k < set.len() ==> !gone((#[trigger] set[k]).0)
                &&& p0 matches means_as::Plan::Map {
                    input: input0,
                    set: set0,
                    keep: keep0,
                    drop: drop0,
                } && input0 == input && set0 == set && keep0 is None && drop0.like.len() == 0
                    && drop0.names.len() == 0
                &&& table(w, *input, at.part(0)) matches Ok(rows) ==> forall|i: int|
                    0 <= i < rows.len() ==> in_order((#[trigger] rows[i]).row)
            }
        })),
    ensures
        gives_so(q, applied(q, t, s), w, p, at),
{
    hide(covers_applied_projected);
    lemma_projected_premises(q, t, s);
    lemma_projected_columns(q, t, s);
    if let Does::Apply(x, stages, _) = s.is {
        let p_last = stages@.last();
        let adds = adds_of(stages@);
        if let Does::Project(of) = p_last.is {
            let items = of@;
            let e = Stage { is: Does::Extend(of), at: p_last.at };
            let gone = dropped(t, x, adds, items);
            let beside = beside_of(q, t, s, adds, e);
            lemma_dropping(w, p, p0, at, gone);
            let all_stages = adds.push(e);
            assert forall|i: int| 0 <= i < all_stages.len() implies (
            #[trigger] all_stages[i]).is is Where || all_stages[i].is is Extend by {
                if i < adds.len() {
                    assert(all_stages[i] == adds[i]);
                    assert(super::applied_project::adds_new(adds));
                }
            }
            lemma_stored_stays(q, expanded(q, t, s), all_stages, all_stages.len());
            lemma_parts(q, t, s, x, all_stages);
            assert(expanded(q, t, s).stored == t.stored);
            match table(w, p0, at) {
                Err(stop) => {
                    lemma_projected_allows(q, t, s, x, adds, items, p_last, e, Err(stop));
                },
                Ok(rows0) => {
                    let all = bare_rows(rows0);
                    lemma_projected_allows(q, t, s, x, adds, items, p_last, e, Ok(all));
                    let rows = table(w, p, at)->Ok_0;
                    let out = bare_rows(rows);
                    assert(out =~= super::applied_project::without(all, gone));
                    assert forall|i: int| 0 <= i < out.len() implies fits_row(
                        q,
                        applied(q, t, s),
                        #[trigger] out[i],
                    ) by {
                        let row = all[i];
                        assert(fits_row(q, beside, row));
                        assert(out[i] == less(row, gone));
                        lemma_filter_in_order(row, |c: (Text, Value)| !gone(c.0));
                        lemma_less_map(row, gone);
                        assert forall|name: Text| #[trigger]
                            found(applied(q, t, s).columns, name) == Some(Type::Str)
                                && q.names.contains(name) implies as_map(out[i]).contains_key(
                            kept_as(applied(q, t, s).stored, name),
                        ) && !(opentide_semantics::value::one(
                            as_map(out[i])[kept_as(applied(q, t, s).stored, name)],
                        ) is Missing) by {
                            lemma_found_stays(beside.columns, name, gone);
                            assert(beside.stored == t.stored);
                            assert(!gone(name) && found(beside.columns, name) == Some(Type::Str));
                            // A name that goes is kept as it is written: it starts with no `$`.
                            let key = kept_as(beside.stored, name);
                            assert(!gone(key)) by {
                                if gone(key) {
                                    assert(touched(t, x, adds, key));
                                    assert(kept_as(Map::empty(), key) == key);
                                    if name.len() > 0 && name[0] == '$' {
                                        assert(key.len() == name.len() + 1 && key[0] == '$');
                                        assert(doubled(key).len() == key.len() + 1);
                                    }
                                }
                            }
                        }
                    }
                },
            }
        }
    }
}

// ------------------------------------------------------------------ the step of the walk
/// What the walk of the items and the drop promise, over the table that the stages of `where`
/// and `extend` make: a step to the table of `mv-apply`.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_step(
    before: Kql,
    mid: Table,
    after: Kql,
    wide: Table,
    to: Table,
    gone: Seq<String>,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
    c: Tabled,
    e: Stage,
)
    requires
        covers_applied_projected(q, t, s),
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            &&& e == Stage { is: Does::Extend(of), at: stages@.last().at }
            &&& c == after_stages(q, expanded(q, t, s), adds, adds.len())
            &&& walks_extend(before, mid, after, wide, of@)
            &&& walks_beside(before, mid, after, wide, of@)
            &&& forall|n: Text| #[trigger] names_gone(gone)(n) == dropped(t, x, adds, of@)(n)
        })),
        is_dropped(wide, to, gone),
        at_work(before, mid, q, c),
        sees(q, w),
        after.s.large().len() >= before.s.large().len(),
    ensures
        carries(before, mid, after, to, q, c, applied(q, t, s)),
{
    hide(covers_applied_projected);
    lemma_projected_premises(q, t, s);
    lemma_projected_columns(q, t, s);
    lemma_projected_covers(q, t, s);
    if let Does::Apply(x, stages, _) = s.is {
        let adds = adds_of(stages@);
        if let Does::Project(of) = stages@.last().is {
            let items = of@;
            let went = dropped(t, x, adds, items);
            let b = after_stage(q, c, e);
            let made = applied(q, t, s);
            assert(stages@ =~= adds.push(stages@.last()));
            lemma_projected_open(q, t, s, x, adds, items, stages@.last(), e);
            assert(beside_of(q, t, s, adds, e) == b) by {
                lemma_same_start(q, expanded(q, t, s), adds.push(e), adds, adds.len());
                assert(adds.push(e)[adds.len() as int] == e);
            }
            assert(covers_stage(q, c, e));
            assert(walks_stage(before, mid, after, wide, e));
            assert(carries(before, mid, after, wide, q, c, b));
            if after.s.large().len() == before.s.large().len() {
                if after.work < super::MOST_WORK && at_work(after, wide, q, b) {
                    assert(made.columns =~= known(to.columns@)) by {
                        assert(stays_of(names_gone(gone)) =~= stays_of(went));
                    }
                }
                if had_room(before, after) && stands(before, mid, q, c) && may_name(
                    before,
                    after,
                    c,
                ) {
                    assert(beside_asked(before, mid, q, w, c, e));
                    let set = choose|set: Seq<(String, Term)>| #[trigger]
                        sets_beside(after, mid, wide, set, q, c, items);
                    lemma_dropped_stands(after, mid, wide, to, set, gone, q, w, t, s, c, e);
                }
            }
        }
    }
}

// ------------------------------------------------------------------ as a stage
/// What a covered `mv-apply` that ends in a `project` is as a stage.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_stage(q: Asked, t: Tabled, of: Stage)
    requires
        covers_applied_projected(q, t, of),
    ensures
        after_stage(q, t, of) == applied(q, t, of),
        shape_step(q, t, of).columns == applied(q, t, of).columns,
        shape_step(q, t, of).open == applied(q, t, of).open,
        shape_step(q, t, of).stored == t.stored,
        shape_step(q, t, of).given == t.given,
        after_stage(q, t, of).stored == t.stored,
        after_stage(q, t, of).given == t.given,
{
    hide(covers_applied_projected);
    lemma_projected_premises(q, t, of);
    if let Does::Apply(x, stages, _) = of.is {
        let p = stages@.last();
        let adds = adds_of(stages@);
        assert(stages@ =~= adds.push(p));
        if let Does::Project(items) = p.is {
            let e = Stage { is: Does::Extend(items), at: p.at };
            lemma_parts(q, t, of, x, adds.push(e));
            lemma_shape_is(q, t, of, t, of, x, adds, items@, p);
        }
    }
}

/// The same of the columns from another table of the same ones.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_same(q: Asked, was: Tabled, before: Tabled, of: Stage)
    requires
        was.columns == before.columns,
        was.open == before.open,
        was.stored == before.stored,
        was.given == before.given,
        covers_applied_projected(q, before, of),
    ensures
        ({
            let (is, made) = (shape_step(q, was, of), after_stage(q, before, of));
            is.columns == made.columns && is.open == made.open && is.stored == made.stored
                && is.given == made.given
        }),
{
    hide(covers_applied_projected);
    lemma_projected_premises(q, before, of);
    lemma_projected_stage(q, before, of);
    if let Does::Apply(x, stages, _) = of.is {
        let p = stages@.last();
        let adds = adds_of(stages@);
        assert(stages@ =~= adds.push(p));
        if let Does::Project(items) = p.is {
            let e = Stage { is: Does::Extend(items), at: p.at };
            lemma_parts(q, before, of, x, adds.push(e));
            lemma_same_lists(was, before, x);
            lemma_shape_is(q, was, of, before, of, x, adds, items@, p);
        }
    }
}

/// The shape of such a stage over a table of the same columns is that of `mv-apply` of it.
#[verifier::spinoff_prover]
proof fn lemma_shape_is(
    q: Asked,
    was: Tabled,
    of: Stage,
    t: Tabled,
    s: Stage,
    x: Expand,
    adds: Seq<Stage>,
    items: Seq<Item>,
    p: Stage,
)
    requires
        of == s,
        s.is matches Does::Apply(y, stages, _) && y == x && stages@ == adds.push(p),
        p.is matches Does::Project(l) && l@ == items,
        adds_new(adds),
        was.columns == t.columns,
        was.open == t.open,
        was.stored == t.stored,
        was.given == t.given,
        well_listed(t, x),
        well_listed(was, x),
        names_once(t.columns, x),
    ensures
        shape_step(q, was, s).columns == applied(q, t, s).columns,
        shape_step(q, was, s).open == applied(q, t, s).open,
        shape_step(q, was, s).stored == t.stored,
        shape_step(q, was, s).given == t.given,
{
    hide(after_stages);
    hide(after_stage);
    hide(applied_columns);
    let stages = adds.push(p);
    let k = adds.len();
    let n = stages.len();
    lemma_same_lists(was, t, x);
    let start = sub_table(t, x, Seq::empty());
    let other = sub_table(was, x, Seq::empty());
    assert forall|j: int| 0 <= j < stages.len() implies !((#[trigger] stages[j]).is is Sort) by {
        if j < k {
            assert(stages[j] == adds[j]);
        }
    }
    assert(stages[k as int] == p);
    lemma_applied_stages(q, start, s, n);
    lemma_same_start(q, start, stages, adds, k);
    lemma_shape_prefix(q, start, other, s, adds, p);
    let a = shape_applied(q, other, s, k);
    let b = after_stages(q, start, adds, k);
    assert(shape_applied(q, other, s, n) == shape_step(q, a, p));
    assert(stages_of(s) == n);
    assert(applied_stages(q, start, s, n) == after_stage(q, b, p)) by {
        reveal_with_fuel(after_stages, 2);
    }
    lemma_shape_last(q, a, b, p, items);
    let (left, right) = (shape_step(q, a, p), after_stage(q, b, p));
    lemma_columns_alike(t, x, left, right);
    let whole = shape_applied(q, other, s, n);
    assert(shape_step(q, was, s).columns == applied_columns(was, x, whole) && shape_step(
        q,
        was,
        s,
    ).open == (was.open || whole.open) && shape_step(q, was, s).stored == was.stored && shape_step(
        q,
        was,
        s,
    ).given == was.given);
}

/// The shape after the stages before the `project`, from a table of the same columns, is the
/// table that they make.
proof fn lemma_shape_prefix(
    q: Asked,
    start: Tabled,
    other: Tabled,
    s: Stage,
    adds: Seq<Stage>,
    p: Stage,
)
    requires
        s.is matches Does::Apply(_, stages, _) && stages@ == adds.push(p),
        adds_new(adds),
        other.columns == start.columns,
        other.open == start.open,
        other.stored == start.stored,
        other.given == start.given,
    ensures
        ({
            let a = shape_applied(q, other, s, adds.len());
            let b = after_stages(q, start, adds, adds.len());
            a.columns == b.columns && a.open == b.open && a.stored == b.stored && a.given == b.given
        }),
{
    let k = adds.len();
    assert(adds_only(adds)) by {
        assert forall|j: int| 0 <= j < adds.len() implies is_added(#[trigger] adds[j]) by {}
    }
    assert forall|j: int| 0 <= j < adds.len() implies #[trigger] adds[j] == adds.push(p)[j] by {}
    lemma_shape_alike(q, start, other, s, adds, k);
    lemma_shape_walked(q, start, s, adds, k);
    lemma_shape_stays(q, start, adds, k);
    let c = shape_applied(q, start, s, k);
    let b = after_stages(q, start, adds, k);
    assert(c == said_of(b, c.may));
}

/// A `project` of tables of the same columns makes the same shape.
proof fn lemma_shape_last(q: Asked, a: Tabled, b: Tabled, p: Stage, items: Seq<Item>)
    requires
        p.is matches Does::Project(l) && l@ == items,
        a.columns == b.columns,
        a.open == b.open,
        a.stored == b.stored,
        a.given == b.given,
    ensures
        shape_step(q, a, p).columns == after_stage(q, b, p).columns,
        shape_step(q, a, p).open == after_stage(q, b, p).open,
{
    lemma_types(q, b, a, p, items.len());
}

// ------------------------------------------------------------------ the walk after the expansion
/// The walk of the items and the drop, with what was too large set aside and the plan placed
/// and eased, after the walk of the expansion and the stages: a step to the table of `mv-apply`.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_projected_at(
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    clean: Kql,
    walked: Kql,
    wide: Table,
    dropped: Table,
    gone: Seq<String>,
    placed: Plan,
    done: Kql,
    to: Table,
    after: Kql,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
    c: Tabled,
    e: Stage,
)
    requires
        covers_applied_projected(q, t, s),
        s.is matches Does::Apply(x, stages, _) && (stages@.last().is matches Does::Project(of) && ({
            let adds = adds_of(stages@);
            &&& e == Stage { is: Does::Extend(of), at: stages@.last().at }
            &&& c == after_stages(q, expanded(q, t, s), adds, adds.len())
            &&& walks_extend(clean, between, walked, wide, of@)
            &&& walks_beside(clean, between, walked, wide, of@)
            &&& forall|n: Text| #[trigger]
                names_gone(gone)(n) == super::applied_project::dropped(t, x, adds, of@)(n)
        })),
        is_dropped(wide, dropped, gone),
        at_work(k, from, q, t),
        sees(q, w),
        carries(k, from, mid, between, q, t, c),
        mid.work < super::MOST_WORK,
        clean.work == mid.work,
        clean.s.follows() == mid.s.follows(),
        clean.s.named() == mid.s.named(),
        clean.s.large().len() == 0,
        reads_alike(mid, clean),
        dressed(placed.formal(), dropped.plan.formal()),
        to.columns == dropped.columns,
        to.open == dropped.open,
        to.copies == dropped.copies,
        to.order == dropped.order,
        to.split == dropped.split,
        walked.s.follows() == done.s.follows(),
        done.s.large() == walked.s.large(),
        done.work == walked.work,
        reads_alike(walked, done),
        to.plan == placed && done.s.named() == walked.s.named() || exists|name: Text|
            !is_named(walked.s.named(), name) && name != "main"@ && done.s.named()
                == walked.s.named().push((name, placed.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == mid.s.large() + done.s.large(),
        reads_alike(done, after),
    ensures
        carries(k, from, after, to, q, t, applied(q, t, s)),
{
    hide(covers_applied_projected);
    hide(after_stages);
    hide(applied);
    assert(after.s.large().len() == mid.s.large().len() + done.s.large().len());
    assert(mid.s.large().len() >= k.s.large().len());
    lemma_projected_beside(q, t, s, c);
    if after.s.large().len() == k.s.large().len() {
        assert(mid.s.large().len() == k.s.large().len());
        assert(moves_on(k, mid));
        assert(works(mid, between, q, c));
        assert(at_work(mid, between, q, c));
        lemma_knows_on(mid, clean, q);
        assert(at_work(clean, between, q, c));
        let made = applied(q, t, s);
        lemma_projected_step(clean, between, walked, wide, dropped, gone, q, w, t, s, c, e);
        lemma_eased_at(clean, between, between, walked, dropped, placed, done, to, q, c, made);
        assert(carries(clean, between, done, to, q, c, made));
        assert(moves_on(clean, done));
        assert(moves_on(k, after));
        assert(works(after, to, q, made)) by {
            assert(works(done, to, q, made));
            if after.work < super::MOST_WORK {
                lemma_knows_on(done, after, q);
            }
        }
        if had_room(k, after) && stands(k, from, q, t) && may_name(k, after, t) {
            if t.beside is Some {
                assert(extends(mid.s.named(), done.s.named()));
                assert(mid.s.named() =~= k.s.named());
                assert(done.s.named() =~= mid.s.named());
            }
            assert(had_room(k, mid));
            assert(stands(mid, between, q, c));
            assert(stands(clean, between, q, c));
            assert(had_room(clean, done));
            assert(stands(done, to, q, made));
        }
    }
}

/// Its rows are in the place of the table before it, as those before the `project` are.
#[verifier::spinoff_prover]
proof fn lemma_projected_beside(q: Asked, t: Tabled, s: Stage, c: Tabled)
    requires
        covers_applied_projected(q, t, s),
        s.is matches Does::Apply(x, stages, _) && ({
            let adds = adds_of(stages@);
            c == after_stages(q, expanded(q, t, s), adds, adds.len())
        }),
    ensures
        c.beside == t.beside,
        applied(q, t, s).beside == t.beside,
{
    hide(covers_applied_projected);
    hide(after_stages);
    hide(covers_adds);
    lemma_projected_adds(q, t, s);
    if let Does::Apply(_, stages, _) = s.is {
        let adds = adds_of(stages@);
        lemma_adds_beside(q, expanded(q, t, s), adds, adds.len());
    }
}

/// What the walk of the stages before the `project` asks of what is covered.
pub(in crate::kql) proof fn lemma_projected_adds(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied_projected(q, t, s),
    ensures
        t.stored == Map::<Text, Text>::empty(),
        expanded(q, t, s).beside == t.beside,
        s.is matches Does::Apply(_, stages, _) && ({
            let adds = adds_of(stages@);
            &&& covers_adds(q, expanded(q, t, s), adds)
            &&& after_stages(q, expanded(q, t, s), adds, adds.len()).stored == t.stored
        }),
{
    hide(covers_pipeline);
    hide(covers_expand);
    hide(covers_computed);
    hide(covers_extend);
    lemma_projected_premises(q, t, s);
    if let Does::Apply(x, stages, _) = s.is {
        let p = stages@.last();
        let adds = adds_of(stages@);
        if let Does::Project(items) = p.is {
            let e = Stage { is: Does::Extend(items), at: p.at };
            lemma_parts(q, t, s, x, adds.push(e));
            let u = expanded(q, t, s);
            assert(u == said_of(sub_table(t, x, Seq::empty()), u.may));
            assert(u.stored == t.stored);
            lemma_shape_stays(q, u, adds, adds.len());
        }
    }
}

} // verus!
