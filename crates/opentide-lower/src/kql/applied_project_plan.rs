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

use super::applied_project::{
    adds_of, beside_of, covers_applied_projected, dropped, lemma_projected_allows,
    lemma_projected_columns, lemma_projected_premises, stays_of, touched,
};
use super::applied_rows::lemma_parts;
use super::extended::bared;
use super::meaning::tables::expanded::{applied, expanded};
use super::meaning::{Asked, Tabled, found, kept_as};
use super::staged::{after_stage, after_stages, all_fit, bare_rows, fits_row, gives_so};
use super::tree::{Does, Stage};
use super::types::Type;
use crate::esql::value::doubled;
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
proof fn lemma_found_stays(columns: Seq<(Text, Type)>, name: Text, gone: spec_fn(Text) -> bool)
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

} // verus!
