//! `mv-apply` that ends in a `project` of named items (#5243): its stages of `where` and
//! `extend`, then the items set beside the row as an `extend` would, by one `map` that also
//! drops what the `project` leaves out. What the proof is said of is in
//! `kql::applied_project_plan`.
//!
//! Verus: pending #5243

use opentide_core::ByteSpan;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

use super::added::are_new;
use super::applied::only_adds;
#[cfg(verus_keep_ghost)]
use crate::form::{Plan, Value as _};
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::MOST_WORK;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{
    covers_adds, covers_applied, covers_applied_in_place, covers_list, lemma_walk_adds,
};
#[cfg(verus_keep_ghost)]
use crate::kql::applied_project::{
    added, adds_new, adds_of, covers_applied_projected, dropped as goes, given,
    lemma_projected_premises, stays_of, touched,
};
#[cfg(verus_keep_ghost)]
use crate::kql::applied_project_plan::{
    is_dropped, lemma_projected_adds, lemma_projected_at, names_gone,
};
#[cfg(verus_keep_ghost)]
use crate::kql::applied_where::{adds_only, is_added};
#[cfg(verus_keep_ghost)]
use crate::kql::beside::lemma_found_has;
#[cfg(verus_keep_ghost)]
use crate::kql::computed::covers_computed;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::covers_extend;
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{all_new, item_name};
#[cfg(verus_keep_ghost)]
use crate::kql::extended::{walks_beside, walks_extend};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::frame::reads_alike;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::expanded::{applied, expanded, is_listed, list_name};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::rows::has_column;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::{Asked, Tabled};
#[cfg(verus_keep_ghost)]
use crate::kql::sorted::order_is_read;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::covers_expand;
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{after_stages, walks_stages};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{at_work, carries, sees};
#[cfg(verus_keep_ghost)]
use crate::kql::topped::has_no_order;
#[cfg(verus_keep_ghost)]
use crate::kql::tree::Expand;
use crate::kql::tree::{Does, Gives, Item, Stage};
use crate::kql::types::{Columns, Table};
#[cfg(verus_keep_ghost)]
use crate::made::dressed;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{adds as adds_members, lemma_adds_one};
#[cfg(verus_keep_ghost)]
use crate::made::{each, put_in};
#[cfg(verus_keep_ghost)]
use crate::session::{is_named, refers};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// What is asked of the walk: a covered `mv-apply` of one list under the name `new`, whose
/// expansion is walked to `between`.
pub(in crate::kql) open spec fn projected_asked(
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
    stages: Seq<Stage>,
    of: Seq<Item>,
    new: Text,
    ordered: bool,
) -> bool {
    &&& at_work(k, from, q, t)
    &&& sees(q, w)
    &&& covers_applied_projected(q, t, s)
    &&& ordered == order_is_read(q.names)
    &&& carries(k, from, mid, between, q, t, expanded(q, t, s))
    &&& s.is matches Does::Apply(x, all, _) && all@.len() > 0 && adds_of(all@) == stages && (
    all@.last().is matches Does::Project(items) && items@ == of) && x.lists@.len() == 1
        && x.index is None && list_name(t, x.lists@[0].0) == Some(new)
}

/// What the walk promises: a step to the table of `mv-apply`.
pub(in crate::kql) open spec fn walks_projected(
    mid: Kql,
    between: Table,
    after: Kql,
    to: Table,
    stages: Seq<Stage>,
    of: Seq<Item>,
    new: Text,
    ordered: bool,
) -> bool {
    forall|k: Kql, from: Table, q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger projected_asked(k, from, mid, between, q, w, t, s, stages, of, new, ordered)]
        projected_asked(k, from, mid, between, q, w, t, s, stages, of, new, ordered) ==> carries(
            k,
            from,
            after,
            to,
            q,
            t,
            applied(q, t, s),
        )
}

} // verus!

/// Whether one of the items gives a column of this name.
#[verus_spec(r =>
    requires
        all_new(items@),
    ensures
        r == given(items@, name@),
)]
pub(super) fn gives_name(items: &[Item], name: &str) -> bool {
    let wanted = name.to_owned();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            all_new(items@),
            wanted@ == name@,
            forall|j: int| 0 <= j < i ==> item_name(#[trigger] items@[j]) != name@,
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if let Gives::Named(new, _) = &items[i].gives {
            if *new == wanted {
                proof! { assert(item_name(items@[i as int]) == name@); }
                return true;
            }
        } else {
            proof! { assert(crate::kql::extended::is_new(items@[i as int])); }
            return false;
        }
        i += 1;
    }
    false
}

verus! {

/// Whether the stages before the `project` can be walked and then dropped: `where` and `extend`
/// of new names, none a column of the table and none that the `project` gives, and a list
/// that the `project` gives under its name is a column of the table.
pub(in crate::kql) open spec fn fits_beside(
    columns: Seq<(Text, crate::kql::types::Type)>,
    adds: Seq<Stage>,
    of: Seq<Item>,
    new: Text,
) -> bool {
    &&& adds_new(adds)
    &&& forall|name: Text| #[trigger]
        added(adds, name) ==> !has_column(columns, name) && !given(of, name)
    &&& given(of, new) ==> has_column(columns, new)
}

/// One name more among these.
proof fn lemma_one_more_gone(names: Seq<String>, name: String)
    ensures
        forall|n: Text| #[trigger]
            names_gone(names.push(name))(n) == (names_gone(names)(n) || n == name@),
{
    let of = names.map_values(|g: String| g@);
    assert(names.push(name).map_values(|g: String| g@) =~= of.push(name@));
    assert forall|n: Text| #[trigger]
        names_gone(names.push(name))(n) == (names_gone(names)(n) || n == name@) by {
        let more = of.push(name@);
        if of.contains(n) {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == n;
            assert(more[i] == n);
        }
        if n == name@ {
            assert(more[of.len() as int] == n);
        }
    }
}

/// Whether one of the first `n` of the items names this.
proof fn lemma_given_more(items: Seq<Item>, n: int, name: Text)
    requires
        0 <= n < items.len(),
    ensures
        given(items.take(n + 1), name) == (given(items.take(n), name) || item_name(items[n])
            == name),
{
    let (less, more) = (items.take(n), items.take(n + 1));
    if given(less, name) {
        let j = choose|j: int| 0 <= j < less.len() && item_name(#[trigger] less[j]) == name;
        assert(more[j] == less[j]);
    }
    if item_name(items[n]) == name {
        assert(more[n] == items[n]);
    }
    if given(more, name) {
        let j = choose|j: int| 0 <= j < more.len() && item_name(#[trigger] more[j]) == name;
        if j < n {
            assert(less[j] == more[j]);
        }
    }
}

/// The same of the stages.
proof fn lemma_added_more(adds: Seq<Stage>, n: int, name: Text)
    requires
        0 <= n < adds.len(),
    ensures
        added(adds.take(n + 1), name) == (added(adds.take(n), name) || (
        adds[n].is matches Does::Extend(items) && given(items@, name))),
{
    let (less, more) = (adds.take(n), adds.take(n + 1));
    if added(less, name) {
        let j = choose|j: int|
            0 <= j < less.len() && ((#[trigger] less[j]).is matches Does::Extend(items) && given(
                items@,
                name,
            ));
        assert(more[j] == less[j]);
    }
    if adds[n].is matches Does::Extend(items) && given(items@, name) {
        assert(more[n] == adds[n]);
    }
    if added(more, name) {
        let j = choose|j: int|
            0 <= j < more.len() && ((#[trigger] more[j]).is matches Does::Extend(items) && given(
                items@,
                name,
            ));
        if j < n {
            assert(less[j] == more[j]);
        }
    }
}

/// Stages of `where` and of new names only add.
pub(in crate::kql) proof fn lemma_new_adds(of: Seq<Stage>)
    requires
        adds_new(of),
    ensures
        adds_only(of),
{
    assert forall|i: int| 0 <= i < of.len() implies is_added(#[trigger] of[i]) by {}
}

/// What a covered `mv-apply` is like, as the lowering asks of it.
#[verifier::spinoff_prover]
pub(in crate::kql) proof fn lemma_covered_shape(q: Asked, t: Tabled, s: Stage)
    requires
        covers_applied(q, t, s),
    ensures
        !t.open,
        covers_list(q, t, s),
        s.is matches Does::Apply(_, all, _) && !adds_only(all@) ==> covers_applied_projected(
            q,
            t,
            s,
        ),
        s.is matches Does::Apply(x, stages, _) && !x.as_arrays && (covers_expand(q, t, x)
            || covers_computed(q, t, x)) && (adds_only(stages@) || (stages@.len() > 0 && (
        stages@.last().is matches Does::Project(items) && {
            let front = stages@.drop_last();
            &&& adds_only(front)
            &&& adds_new(front)
            &&& all_new(items@)
            &&& forall|name: Text| #[trigger]
                added(front, name) ==> !has_column(t.columns, name) && !given(items@, name)
            &&& forall|name: Text| #[trigger]
                is_listed(t, x, name) && given(items@, name) ==> has_column(t.columns, name)
        }))),
{
    hide(covers_list);
    hide(covers_adds);
    hide(covers_extend);
    hide(covers_expand);
    hide(covers_computed);
    if covers_applied_projected(q, t, s) {
        lemma_projected_premises(q, t, s);
        if let Does::Apply(x, stages, _) = s.is {
            if let Does::Project(items) = stages@.last().is {
                let front = adds_of(stages@);
                assert(front == stages@.drop_last());
                lemma_new_adds(front);
                assert forall|name: Text| #[trigger] added(front, name) implies !has_column(
                    t.columns,
                    name,
                ) && !given(items@, name) by {
                    assert(touched(t, x, front, name));
                }
                assert forall|name: Text| #[trigger]
                    is_listed(t, x, name) && given(items@, name) implies has_column(
                    t.columns,
                    name,
                ) by {
                    assert(touched(t, x, front, name));
                }
            }
        }
    } else {
        reveal(covers_applied_in_place);
    }
}

/// Of one list under a name, what is listed is that name.
pub(super) proof fn lemma_one_listed(t: Tabled, x: Expand, n: Text, new: Text)
    requires
        x.lists@.len() == 1,
        list_name(t, x.lists@[0].0) == Some(new),
    ensures
        is_listed(t, x, n) == (n == new),
{
    if n == new {
        assert(list_name(t, x.lists@[0].0) == Some(n));
    }
}

/// A node with a `drop` more is the node with it.
proof fn lemma_drop_added(from: Plan, to: Plan, gone: Seq<String>)
    requires
        put_in(from.formal(), "drop"@, each(gone), to.formal()),
    ensures
        adds_members(from.formal(), to.formal(), seq![("drop"@, each(gone))]),
{
    lemma_adds_one(from.formal(), "drop"@, each(gone), to.formal());
}

/// Where no name goes, every column stays.
proof fn lemma_all_columns_stay(
    columns: Seq<(Text, crate::kql::types::Type)>,
    keep: spec_fn((Text, crate::kql::types::Type)) -> bool,
)
    requires
        forall|c: (Text, crate::kql::types::Type)| #[trigger] keep(c),
    ensures
        columns.filter(keep) == columns,
{
    crate::told::lemma_all_stay(columns, keep);
}

/// The walk after the expansion, from what each part of it promises.
#[verifier::spinoff_prover]
proof fn lemma_projected_walk(
    mid: Kql,
    between: Table,
    k2: Kql,
    walked_adds: Table,
    clean: Kql,
    done0: Kql,
    widened: Table,
    bare: Table,
    gone: Seq<String>,
    set: Plan,
    done: Kql,
    eased: Table,
    after: Kql,
    r: Table,
    adds: Seq<Stage>,
    of: Seq<Item>,
    new: Text,
    ordered: bool,
)
    requires
        walks_stages(ordered, mid, between, k2, walked_adds, adds),
        k2.s.large().len() >= mid.s.large().len(),
        k2.work < MOST_WORK,
        clean.work == k2.work,
        clean.s.follows() == k2.s.follows(),
        clean.s.named() == k2.s.named(),
        clean.s.large().len() == 0,
        reads_alike(k2, clean),
        walks_extend(clean, walked_adds, done0, widened, of),
        walks_beside(clean, walked_adds, done0, widened, of),
        is_dropped(widened, bare, gone),
        forall|n: Text| #[trigger]
            names_gone(gone)(n) == ((n == new || added(adds, n)) && !given(of, n)),
        dressed(set.formal(), bare.plan.formal()),
        eased.columns == bare.columns,
        eased.open == bare.open,
        eased.copies == bare.copies,
        eased.order == bare.order,
        eased.split == bare.split,
        done0.s.follows() == done.s.follows(),
        done.s.large() == done0.s.large(),
        done.work == done0.work,
        reads_alike(done0, done),
        eased.plan == set && done.s.named() == done0.s.named() || exists|name: Text|
            !is_named(done0.s.named(), name) && name != "main"@ && done.s.named()
                == done0.s.named().push((name, set.formal())) && #[trigger] refers(
                eased.plan.formal(),
                name,
            ),
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == k2.s.large() + done.s.large(),
        reads_alike(done, after),
        eased.order@.len() == 0 ==> r == eased,
        eased.order@.len() > 0 ==> has_no_order(eased, r),
    ensures
        walks_projected(mid, between, after, r, adds, of, new, ordered),
{
    assert forall|k: Kql, from: Table, q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger projected_asked(k, from, mid, between, q, w, t, s, adds, of, new, ordered)]
        projected_asked(k, from, mid, between, q, w, t, s, adds, of, new, ordered) implies carries(
        k,
        from,
        after,
        r,
        q,
        t,
        applied(q, t, s),
    ) by {
        lemma_projected_asked(
            k,
            from,
            mid,
            between,
            k2,
            walked_adds,
            clean,
            done0,
            widened,
            bare,
            gone,
            set,
            done,
            eased,
            after,
            q,
            w,
            t,
            s,
            adds,
            of,
            new,
            ordered,
        );
        lemma_unordered_carries(k, from, after, eased, r, q, t, applied(q, t, s));
    }
}

/// The same at one table.
#[verifier::spinoff_prover]
proof fn lemma_projected_asked(
    k: Kql,
    from: Table,
    mid: Kql,
    between: Table,
    k2: Kql,
    walked_adds: Table,
    clean: Kql,
    done0: Kql,
    widened: Table,
    bare: Table,
    gone: Seq<String>,
    set: Plan,
    done: Kql,
    eased: Table,
    after: Kql,
    q: Asked,
    w: World,
    t: Tabled,
    s: Stage,
    adds: Seq<Stage>,
    of: Seq<Item>,
    new: Text,
    ordered: bool,
)
    requires
        projected_asked(k, from, mid, between, q, w, t, s, adds, of, new, ordered),
        walks_stages(ordered, mid, between, k2, walked_adds, adds),
        k2.s.large().len() >= mid.s.large().len(),
        k2.work < MOST_WORK,
        clean.work == k2.work,
        clean.s.follows() == k2.s.follows(),
        clean.s.named() == k2.s.named(),
        clean.s.large().len() == 0,
        reads_alike(k2, clean),
        walks_extend(clean, walked_adds, done0, widened, of),
        walks_beside(clean, walked_adds, done0, widened, of),
        is_dropped(widened, bare, gone),
        forall|n: Text| #[trigger]
            names_gone(gone)(n) == ((n == new || added(adds, n)) && !given(of, n)),
        dressed(set.formal(), bare.plan.formal()),
        eased.columns == bare.columns,
        eased.open == bare.open,
        eased.copies == bare.copies,
        eased.order == bare.order,
        eased.split == bare.split,
        done0.s.follows() == done.s.follows(),
        done.s.large() == done0.s.large(),
        done.work == done0.work,
        reads_alike(done0, done),
        eased.plan == set && done.s.named() == done0.s.named() || exists|name: Text|
            !is_named(done0.s.named(), name) && name != "main"@ && done.s.named()
                == done0.s.named().push((name, set.formal())) && #[trigger] refers(
                eased.plan.formal(),
                name,
            ),
        after.work == done.work,
        after.s.follows() == done.s.follows(),
        after.s.named() == done.s.named(),
        after.s.large() == k2.s.large() + done.s.large(),
        reads_alike(done, after),
    ensures
        carries(k, from, after, eased, q, t, applied(q, t, s)),
{
    hide(covers_applied_projected);
    lemma_projected_adds(q, t, s);
    let u = expanded(q, t, s);
    lemma_walk_adds(ordered, k, from, mid, between, k2, walked_adds, adds, q, w, t, u);
    let c = after_stages(q, u, adds, adds.len());
    if let Does::Apply(x, all, _) = s.is {
        if let Does::Project(items) = all@.last().is {
            let e = Stage { is: Does::Extend(items), at: all@.last().at };
            assert forall|n: Text| #[trigger] names_gone(gone)(n) == goes(t, x, adds, of)(n) by {
                lemma_one_listed(t, x, n, new);
            }
            lemma_projected_at(
                k,
                from,
                k2,
                walked_adds,
                clean,
                done0,
                widened,
                bare,
                gone,
                set,
                done,
                eased,
                after,
                q,
                w,
                t,
                s,
                c,
                e,
            );
        }
    }
}

/// A table without its order carries what the table does, where that has none or the walk had
/// no room.
proof fn lemma_unordered_carries(
    k: Kql,
    from: Table,
    after: Kql,
    to: Table,
    r: Table,
    q: Asked,
    t: Tabled,
    u: Tabled,
)
    requires
        carries(k, from, after, to, q, t, u),
        to.order@.len() == 0 ==> r == to,
        to.order@.len() > 0 ==> has_no_order(to, r),
    ensures
        carries(k, from, after, r, q, t, u),
{
}

} // verus!

#[verus_spec(r =>
    requires
        all_new(of@),
        adds_new(adds@),
    ensures
        r == fits_beside(known(table.columns@), adds@, of@, new@),
)]
pub(super) fn beside_fits(table: &Table, adds: &[Stage], of: &[Item], new: &str) -> bool {
    if gives_name(of, new) && table.find(new).is_none() {
        proof! { lemma_found_has(known(table.columns@), new@); }
        return false;
    }
    proof! { lemma_found_has(known(table.columns@), new@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= adds@.len(),
            all_new(of@),
            adds_new(adds@),
            given(of@, new@) ==> has_column(known(table.columns@), new@),
            forall|name: Text| #[trigger]
                added(adds@.take(i as int), name) ==> !has_column(known(table.columns@), name)
                    && !given(of@, name),
        decreases adds@.len() - i,
    ))]
    while i < adds.len() {
        proof! {
            assert forall|name: Text|
                #![trigger added(adds@.take(i + 1), name)]
                added(adds@.take(i + 1), name) == (added(adds@.take(i as int), name) || (
                adds@[i as int].is matches Does::Extend(items) && given(items@, name))) by {
                lemma_added_more(adds@, i as int, name);
            }
        }
        if let Does::Extend(items) = &adds[i].is {
            proof! { assert(all_new(items@)); }
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= items@.len(),
                    i < adds@.len(),
                    all_new(of@),
                    all_new(items@),
                    adds@[i as int].is == Does::Extend(*items),
                    forall|name: Text| #[trigger]
                        given(items@.take(j as int), name) ==> !has_column(
                            known(table.columns@),
                            name,
                        ) && !given(of@, name),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                proof! {
                    assert forall|name: Text|
                        #![trigger given(items@.take(j + 1), name)]
                        given(items@.take(j + 1), name) == (given(items@.take(j as int), name)
                            || item_name(items@[j as int]) == name) by {
                        lemma_given_more(items@, j as int, name);
                    }
                    assert(crate::kql::extended::is_new(items@[j as int]));
                }
                let Gives::Named(name, _) = &items[j].gives else {
                    return false;
                };
                proof! { lemma_found_has(known(table.columns@), name@); }
                if table.find(name).is_some() || gives_name(of, name) {
                    proof! {
                        assert(given(items@.take(j + 1), name@));
                        assert(given(items@, name@)) by {
                            assert(item_name(items@[j as int]) == name@);
                        }
                        assert(added(adds@, name@)) by {
                            assert(adds@[i as int].is == Does::Extend(*items));
                        }
                    }
                    return false;
                }
                j += 1;
            }
            proof! { assert(items@.take(j as int) =~= items@); }
        }
        i += 1;
    }
    proof! { assert(adds@.take(i as int) =~= adds@); }
    true
}

/// Whether the stages are `where` and `extend` and after them one `project`: the first and
/// the items.
#[verus_spec(r =>
    ensures
        r matches Some((front, items)) ==> stages@.len() > 0 && front@ == stages@.drop_last()
            && adds_only(front@) && (stages@.last().is matches Does::Project(of) && of@ == items@),
        r is None ==> !(stages@.len() > 0 && stages@.last().is is Project && adds_only(
            stages@.drop_last(),
        )),
)]
pub(super) fn ending_project(stages: &[Stage]) -> Option<(&[Stage], &[Item])> {
    let n = stages.len();
    if n == 0 {
        return None;
    }
    let Does::Project(items) = &stages[n - 1].is else {
        return None;
    };
    let front = slice_subrange(stages, 0, n - 1);
    proof! { assert(front@ =~= stages@.drop_last()); }
    if !only_adds(front) {
        return None;
    }
    Some((front, items.as_slice()))
}

/// Whether each stage is a `where`, or an `extend` of new names.
#[verus_spec(r =>
    ensures
        r == adds_new(stages@),
)]
pub(super) fn only_new(stages: &[Stage]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            adds_new(stages@.take(i as int)),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        let new = match &stages[i].is {
            Does::Where(Some(_)) => true,
            Does::Extend(items) => are_new(items),
            _ => false,
        };
        if !new {
            return false;
        }
        proof! {
            let more = stages@.take(i + 1);
            assert forall|k: int| 0 <= k < more.len() implies match (#[trigger] more[k]).is {
                Does::Where(Some(_)) => true,
                Does::Extend(items) => all_new(items@),
                _ => false,
            } by {
                if k < i {
                    assert(stages@.take(i as int)[k] == more[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(stages@.take(i as int) =~= stages@); }
    true
}

/// The names that go: the list's and those that the stages made, each unless the `project`
/// gives it.
#[verus_spec(r =>
    requires
        all_new(of@),
        adds_new(adds@),
    ensures
        forall|n: Text| #[trigger]
            names_gone(r@)(n) == ((n == new@ || added(adds@, n)) && !given(of@, n)),
)]
#[expect(clippy::collapsible_if, reason = "Verus has no `if let` chains")]
fn names_dropped(new: &str, adds: &[Stage], of: &[Item]) -> Vec<String> {
    let mut gone: Vec<String> = Vec::new();
    proof! {
        assert forall|n: Text| !#[trigger] names_gone(gone@)(n) by {
            assert(gone@.map_values(|g: String| g@) =~= Seq::empty());
        }
        assert forall|n: Text| !#[trigger] added(adds@.take(0), n) by {}
    }
    if !gives_name(of, new) {
        let name = new.to_owned();
        proof! { lemma_one_more_gone(gone@, name); }
        gone.push(name);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= adds@.len(),
            all_new(of@),
            adds_new(adds@),
            forall|n: Text| #[trigger]
                names_gone(gone@)(n) == ((n == new@ || added(adds@.take(i as int), n)) && !given(
                    of@,
                    n,
                )),
        decreases adds@.len() - i,
    ))]
    while i < adds.len() {
        proof! {
            assert forall|name: Text|
                #![trigger added(adds@.take(i + 1), name)]
                added(adds@.take(i + 1), name) == (added(adds@.take(i as int), name) || (
                adds@[i as int].is matches Does::Extend(items) && given(items@, name))) by {
                lemma_added_more(adds@, i as int, name);
            }
        }
        if let Does::Extend(items) = &adds[i].is {
            proof! { assert(all_new(items@)); }
            let mut j = 0;
            proof! {
                assert forall|n: Text| !#[trigger] given(items@.take(0), n) by {}
            }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= items@.len(),
                    i < adds@.len(),
                    all_new(of@),
                    all_new(items@),
                    forall|n: Text| #[trigger]
                        names_gone(gone@)(n) == ((n == new@ || added(adds@.take(i as int), n)
                            || given(items@.take(j as int), n)) && !given(of@, n)),
                decreases items@.len() - j,
            ))]
            while j < items.len() {
                proof! {
                    assert forall|name: Text|
                        #![trigger given(items@.take(j + 1), name)]
                        given(items@.take(j + 1), name) == (given(items@.take(j as int), name)
                            || item_name(items@[j as int]) == name) by {
                        lemma_given_more(items@, j as int, name);
                    }
                    assert(crate::kql::extended::is_new(items@[j as int]));
                }
                if let Gives::Named(name, _) = &items[j].gives {
                    if !gives_name(of, name) {
                        let name = name.clone();
                        proof! { lemma_one_more_gone(gone@, name); }
                        gone.push(name);
                    }
                }
                j += 1;
            }
            proof! { assert(items@.take(j as int) =~= items@); }
        }
        i += 1;
    }
    proof! { assert(adds@.take(i as int) =~= adds@); }
    gone
}

/// The columns but those of these names.
#[verus_spec(r =>
    ensures
        known(r@) == known(columns@).filter(stays_of(names_gone(gone@))),
)]
fn columns_without(columns: &Columns, gone: &[String]) -> Columns {
    proof_decl! { let ghost keep = stays_of(names_gone(gone@)); }
    let mut out: Columns = Vec::new();
    let mut i = 0;
    proof! {
        reveal(Seq::filter);
        assert(known(out@) =~= known(columns@).take(0).filter(keep));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            keep == stays_of(names_gone(gone@)),
            known(out@) == known(columns@).take(i as int).filter(keep),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        let mut goes = false;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= gone@.len(),
                i < columns@.len(),
                goes == exists|k: int| 0 <= k < j && (#[trigger] gone@[k])@ == columns@[i as int].0@,
            decreases gone@.len() - j,
        ))]
        while j < gone.len() {
            if gone[j] == columns[i].0 {
                goes = true;
            }
            j += 1;
        }
        proof! {
            let of = gone@.map_values(|g: String| g@);
            let name = columns@[i as int].0@;
            assert(goes == of.contains(name)) by {
                if goes {
                    let k = choose|k: int| 0 <= k < gone@.len() && (#[trigger] gone@[k])@ == name;
                    assert(of[k] == name);
                }
                if of.contains(name) {
                    let k = choose|k: int| 0 <= k < of.len() && of[k] == name;
                    assert(gone@[k]@ == name);
                }
            }
            let all = known(columns@);
            assert(all[i as int] == (name, columns@[i as int].1));
            assert(all.take(i + 1) =~= all.take(i as int).push(all[i as int]));
            reveal(Seq::filter);
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
        }
        if !goes {
            let name = columns[i].0.clone();
            let ty = columns[i].1;
            proof_decl! { let ghost before = out@; }
            out.push((name, ty));
            proof! { assert(known(out@) =~= known(before).push((name@, ty))); }
        }
        i += 1;
    }
    proof! { assert(known(columns@).take(i as int) =~= known(columns@)); }
    out
}

/// A table whose `map` also drops these names, where there are any.
#[verus_spec(r =>
    ensures
        is_dropped(wide, r, gone@),
)]
fn dropping(wide: Table, gone: Vec<String>) -> Table {
    if gone.is_empty() {
        proof! {
            assert(gone@.map_values(|g: String| g@) =~= Seq::empty());
            lemma_all_columns_stay(known(wide.columns@), stays_of(names_gone(gone@)));
        }
        return wide;
    }
    proof_decl! { let ghost was = wide; }
    let mut table = wide;
    table.columns = columns_without(&table.columns, &gone);
    table.copies.these_go(Vec::new(), &gone);
    proof_decl! { let ghost names = gone@; }
    let plan = table.plan.also_dropping(gone);
    proof! { lemma_drop_added(was.plan, plan, names); }
    Table { plan, ..table }
}

#[verus_verify]
impl Kql<'_> {
    /// The walk of an `mv-apply` that ends in a `project`, after the expansion of its list.
    #[verus_spec(r =>
        with
            Ghost(whole): Ghost<Stage>,
        requires
            whole.is matches Does::Apply(_, then, _) && then@.len() > 0 && adds@ == then@.drop_last()
                && (then@.last().is matches Does::Project(items) && items@ == of@),
            adds_new(adds@),
            adds_only(adds@),
            all_new(of@),
        ensures
            walks_projected(*old(self), table, *final(self), r, adds@, of@, new@, ordered),
            final(self).s.large().len() >= old(self).s.large().len(),
        decreases whole, 4nat,
    )]
    pub(super) fn projected_in_place(
        &mut self,
        adds: &[Stage],
        of: &[Item],
        new: &str,
        written: ByteSpan,
        table: Table,
        ordered: bool,
    ) -> Table {
        proof_decl! { let ghost (mid, between) = (*self, table); }
        proof! {
            if let Does::Apply(_, then, _) = whole.is {
                // The stages before the last and its items are parts of the whole.
                vstd::seq::lemma_seq_subrange_decreases(then@, 0, then@.len() - 1);
                vstd::seq::lemma_seq_index_decreases(then@, then@.len() - 1);
            }
        }
        let gone = names_dropped(new, adds, of);
        let made = self.stages_in_place(adds, table, ordered);
        proof_decl! { let ghost (k2, walked_adds) = (*self, made); }
        // Nothing of such a module is kept, as in `stages`.
        if self.is_too_much() {
            proof! {
                assert forall|k: Kql, from: Table, q: Asked, w: World, t: Tabled, s: Stage|
                    #![trigger projected_asked(k, from, mid, between, q, w, t, s, adds@, of@, new@, ordered)]
                    projected_asked(k, from, mid, between, q, w, t, s, adds@, of@, new@, ordered)
                        implies carries(k, from, k2, walked_adds, q, t, applied(q, t, s)) by {
                    lemma_projected_adds(q, t, s);
                    let u = expanded(q, t, s);
                    lemma_walk_adds(
                        ordered, k, from, mid, between, k2, walked_adds, adds@, q, w, t, u,
                    );
                }
            }
            return made;
        }
        let at = self.s.place(written);
        let large = self.s.take_large();
        proof_decl! { let ghost clean = *self; }
        let wide = self.added(made, of);
        proof_decl! { let ghost (done0, widened) = (*self, wide); }
        let dropped = dropping(wide, gone);
        proof_decl! { let ghost bare = dropped; }
        let Table {
            plan,
            columns,
            open,
            order,
            split,
            copies,
        } = dropped;
        let placed = plan.at(at, self.s.via());
        proof_decl! { let ghost set = placed; }
        let plan = self.s.eased(placed);
        proof_decl! { let ghost done = *self; }
        proof! {
            assert(plan == set && done.s.named() == done0.s.named() || exists|name: Text|
                !is_named(done0.s.named(), name) && name != "main"@ && done.s.named()
                    == done0.s.named().push((name, set.formal())) && #[trigger] refers(
                    plan.formal(),
                    name,
                ));
        }
        let to = Table {
            plan,
            columns,
            open,
            order,
            split,
            copies,
        };
        self.s.again_large(large);
        proof_decl! { let ghost eased = to; }
        let r = Self::without_order(to);
        proof! {
            crate::kql::sourced::lemma_hand_kept(done0, done);
            lemma_projected_walk(
                mid, between, k2, walked_adds, clean, done0, widened, bare, gone@, set, done,
                eased, *self, r, adds@, of@, new@, ordered,
            );
        }
        r
    }
}
