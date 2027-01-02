//! `mv-apply` of one plain column of lists (#5243): the expansions that are proved. What the
//! proof is said of is in `kql::spread` and `kql::applied_plan`.
//!
//! Verus: pending #5243
use opentide_core::ByteSpan;
use std::collections::BTreeSet;
use vstd::prelude::*;

use super::columns::reads_all;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{
    holds_star, names_read_around, reads_beyond_row, stage_reads_beyond,
};
#[cfg(verus_keep_ghost)]
use crate::kql::sourced::names_of_query;

use super::added::are_new;
use super::computed::{as_hidden, column_as, whole_value};
use super::lists::{casts_of, lists_by_name, spread};
use super::projected::{beside_fits, ending_project, only_new};
#[cfg(verus_keep_ghost)]
use super::projected::{
    fits_beside, lemma_covered_shape, lemma_new_adds, lemma_one_listed, projected_asked,
    walks_projected,
};
use super::sources::same_names;
use crate::esql::value::stored;
#[cfg(verus_keep_ghost)]
use crate::form::Plan;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::kql::Kql;
#[cfg(verus_keep_ghost)]
use crate::kql::MOST_WORK;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_last::lemma_applied_column_walk;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{
    covers_applied, covers_applied_in_place, covers_applied_list, lemma_applied_at,
    lemma_applied_tables, lemma_expands_alike, lemma_projected_expand, lemma_stages_ended,
    walks_chosen,
};
#[cfg(verus_keep_ghost)]
use crate::kql::applied_plan::{is_applied_by, is_applied_column};
use crate::kql::applied_term::listed_column;
#[cfg(verus_keep_ghost)]
use crate::kql::applied_where::{adds_only, is_added};
#[cfg(verus_keep_ghost)]
use crate::kql::beside::lemma_found_has;
#[cfg(verus_keep_ghost)]
use crate::kql::cast::{are_casts, casts_in};
#[cfg(verus_keep_ghost)]
use crate::kql::computed::{all_hidden, as_list, hides_as, lemma_as_list};
#[cfg(verus_keep_ghost)]
use crate::kql::frame::known;
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::tables::expanded::{applied, expanded, list_name, placed};
#[cfg(verus_keep_ghost)]
use crate::kql::meaning::{Asked, Tabled};
#[cfg(verus_keep_ghost)]
use crate::kql::sorted::order_is_read;
#[cfg(verus_keep_ghost)]
use crate::kql::spread::{
    are_pairs, are_plain_lists, is_list, is_spread, lemma_lists_once, lemma_spread, list_of, makes,
    name_of,
};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{after_stage, at_work, carries, covers_stage, lemma_eased_at, sees};
#[cfg(verus_keep_ghost)]
use crate::kql::staged::{
    lemma_eased, lemma_no_stage, lemma_one_more, lemma_walked, so_far, walks_first, walks_stage,
    walks_stages,
};
use crate::kql::tree::Stands;
use crate::kql::tree::{Does, Expand, Expr, Gives, Item, Says, Stage};
use crate::kql::types::{Table, Type};
#[cfg(verus_keep_ghost)]
use crate::made::says_term;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, lemma_dressed_term};
#[cfg(verus_keep_ghost)]
use crate::profile::RowsSay;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

verus! {

/// Whether this is the name of the one list of an `mv-apply`, where it is covered.
#[verifier::opaque]
spec fn names_list(from: Table, of: Expand, name: Option<Text>) -> bool {
    forall|q: Asked, t: Tabled, s: Stage| #[trigger]
        covers_applied(q, t, s) && t.columns == known(from.columns@) && t.open == from.open && (
        s.is matches Does::Apply(x, _, _) && x == of) ==> name is Some && of.lists@.len() == 1
            && list_name(t, of.lists@[0].0) == name
}

/// An `mv-apply` whose list has no such name, or whose columns beside it do not fit, is not
/// covered.
#[verifier::spinoff_prover]
proof fn lemma_none_beside(
    ordered: bool,
    k: Kql,
    from: Table,
    of: Expand,
    stages: Seq<Stage>,
    last: Option<Seq<Item>>,
    name: Option<Text>,
)
    requires
        names_list(from, of, name),
        match last {
            None => adds_only(stages) && name is None,
            Some(items) => stages.len() > 0 && (stages.last().is matches Does::Project(p) && p@
                == items) && !(name matches Some(new) && !from.open && from.copies.keeps_none()
                && all_new(items) && adds_new(stages.drop_last()) && fits_beside(
                known(from.columns@),
                stages.drop_last(),
                items,
                new,
            )),
        },
    ensures
        forall|s: Stage|
            (s.is matches Does::Apply(x, then, _) && x == of && then@ == stages)
                ==> #[trigger] walks_chosen(ordered, k, from, k, Err(from), s),
{
    hide(covers_applied);
    assert forall|s: Stage|
        (s.is matches Does::Apply(x, then, _) && x == of && then@
            == stages) implies #[trigger] walks_chosen(ordered, k, from, k, Err(from), s) by {
        assert forall|q: Asked, t: Tabled| #[trigger]
            at_work(k, from, q, t) implies !covers_applied(q, t, s) by {
            if covers_applied(q, t, s) {
                reveal(names_list);
                lemma_covered_shape(q, t, s);
                if last is Some {
                    let (items, new) = (last->0, name->0);
                    assert(!adds_only(stages)) by {
                        assert(!is_added(stages[stages.len() - 1]));
                    }
                    lemma_one_listed(t, of, new, new);
                    assert(fits_beside(known(from.columns@), stages.drop_last(), items, new));
                }
            }
        }
    }
}

/// The walk of an `mv-apply` that ends in a `project`, after the expansion of its list, is the
/// walk of the stage.
#[verifier::spinoff_prover]
proof fn lemma_chosen_projected(
    ordered: bool,
    k: Kql,
    from: Table,
    k1: Kql,
    was: Table,
    set: Plan,
    mid: Table,
    after: Kql,
    r: Table,
    of: Expand,
    stages: Seq<Stage>,
    front: Seq<Stage>,
    items: Seq<Item>,
    new: Text,
)
    requires
        forall|q: Asked, w: World, t: Tabled, s: Stage|
            #![trigger at_work(k, from, q, t), sees(q, w), covers_applied(q, t, s)]
            at_work(k, from, q, t) && sees(q, w) && covers_applied(q, t, s) && (
            s.is matches Does::Apply(x, all, _) && x == of && all@ == stages) ==> carries(
                k,
                from,
                k1,
                was,
                q,
                t,
                expanded(q, t, s),
            ),
        mid == (Table { plan: set, ..was }),
        dressed(set.formal(), was.plan.formal()),
        stages.len() > 0,
        front == stages.drop_last(),
        stages.last().is matches Does::Project(last) && last@ == items,
        walks_projected(k1, mid, after, r, front, items, new, ordered),
        names_list(from, of, Some(new)),
    ensures
        forall|s: Stage|
            (s.is matches Does::Apply(x, then, _) && x == of && then@ == stages)
                ==> #[trigger] walks_chosen(ordered, k, from, after, Ok(r), s),
{
    assert forall|s: Stage|
        (s.is matches Does::Apply(x, then, _) && x == of && then@
            == stages) implies #[trigger] walks_chosen(ordered, k, from, after, Ok(r), s) by {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_applied(q, t, s) && ordered
                == order_is_read(q.names) implies carries(
            k,
            from,
            after,
            r,
            q,
            t,
            applied(q, t, s),
        ) by {
            let u = expanded(q, t, s);
            lemma_covered_shape(q, t, s);
            assert(stages.last().is is Project);
            assert(!adds_only(stages)) by {
                assert(!is_added(stages[stages.len() - 1]));
            }
            assert(carries(k, from, k1, was, q, t, u));
            lemma_eased_at(k, from, from, k1, was, set, k1, mid, q, t, u);
            assert(list_name(t, of.lists@[0].0) == Some(new)) by {
                reveal(names_list);
            }
            assert(projected_asked(k, from, k1, mid, q, w, t, s, front, items, new, ordered));
        }
    }
}

/// Of an `mv-apply` whose stages neither only add nor end in a `project` nothing is claimed.
#[verifier::spinoff_prover]
proof fn lemma_none_chosen(ordered: bool, k: Kql, from: Table, of: Expand, stages: Seq<Stage>)
    requires
        !adds_only(stages),
        !(stages.len() > 0 && stages.last().is is Project && adds_only(stages.drop_last())),
    ensures
        forall|s: Stage|
            (s.is matches Does::Apply(x, then, _) && x == of && then@ == stages)
                ==> #[trigger] walks_chosen(ordered, k, from, k, Err(from), s),
{
    assert forall|s: Stage|
        (s.is matches Does::Apply(x, then, _) && x == of && then@
            == stages) implies #[trigger] walks_chosen(ordered, k, from, k, Err(from), s) by {
        assert forall|q: Asked, t: Tabled| #[trigger]
            at_work(k, from, q, t) implies !covers_applied(q, t, s) by {
            if covers_applied(q, t, s) {
                lemma_covered_shape(q, t, s);
            }
        }
    }
}

/// The walk of the expansion alone is the walk of it in an `mv-apply` that ends in a `project`.
#[verifier::spinoff_prover]
proof fn lemma_chosen_expands(
    k: Kql,
    from: Table,
    k1: Kql,
    was: Table,
    of: Expand,
    stages: Seq<Stage>,
    expands: Stage,
)
    requires
        expands.is matches Does::Expand(x) && x == of,
        walks_stage(k, from, k1, was, expands),
        stages.len() > 0,
        stages.last().is is Project,
    ensures
        forall|q: Asked, w: World, t: Tabled, s: Stage|
            #![trigger at_work(k, from, q, t), sees(q, w), covers_applied(q, t, s)]
            at_work(k, from, q, t) && sees(q, w) && covers_applied(q, t, s) && (
            s.is matches Does::Apply(x, all, _) && x == of && all@ == stages) ==> carries(
                k,
                from,
                k1,
                was,
                q,
                t,
                expanded(q, t, s),
            ),
{
    hide(at_work);
    hide(carries);
    hide(covers_applied);
    hide(covers_stage);
    hide(after_stage);
    hide(expanded);
    assert forall|q: Asked, w: World, t: Tabled, s: Stage|
        #![trigger at_work(k, from, q, t), sees(q, w), covers_applied(q, t, s)]
        at_work(k, from, q, t) && sees(q, w) && covers_applied(q, t, s) && (
        s.is matches Does::Apply(x, all, _) && x == of && all@ == stages) implies carries(
        k,
        from,
        k1,
        was,
        q,
        t,
        expanded(q, t, s),
    ) by {
        assert(!adds_only(stages)) by {
            assert(!is_added(stages[stages.len() - 1]));
        }
        lemma_covered_shape(q, t, s);
        lemma_projected_expand(q, t, of, s, expands);
    }
}

/// The walk of an `mv-apply` whose stages only add, after the expansion of its list, is the walk
/// of the stage.
#[verifier::spinoff_prover]
proof fn lemma_chosen_adds(
    ordered: bool,
    k: Kql,
    from: Table,
    k1: Kql,
    was: Table,
    set: Plan,
    mid: Table,
    after: Kql,
    r: Table,
    of: Expand,
    stages: Seq<Stage>,
    expands: Stage,
)
    requires
        expands.is matches Does::Expand(x) && x == of,
        walks_stage(k, from, k1, was, expands),
        mid == (Table { plan: set, ..was }),
        dressed(set.formal(), was.plan.formal()),
        adds_only(stages),
        walks_stages(ordered, k1, mid, after, r, stages),
        after.s.large().len() >= k1.s.large().len(),
    ensures
        forall|s: Stage|
            (s.is matches Does::Apply(x, then, _) && x == of && then@ == stages)
                ==> #[trigger] walks_chosen(ordered, k, from, after, Ok(r), s),
{
    assert forall|s: Stage|
        (s.is matches Does::Apply(x, then, _) && x == of && then@
            == stages) implies #[trigger] walks_chosen(ordered, k, from, after, Ok(r), s) by {
        assert forall|q: Asked, w: World, t: Tabled|
            #![trigger at_work(k, from, q, t), sees(q, w)]
            at_work(k, from, q, t) && sees(q, w) && covers_applied(q, t, s) && ordered
                == order_is_read(q.names) implies carries(
            k,
            from,
            after,
            r,
            q,
            t,
            applied(q, t, s),
        ) by {
            let u = expanded(q, t, s);
            lemma_applied_tables(q, t, of, stages, s, expands);
            assert(expanded(q, t, expands) == u) by {
                reveal(covers_applied_in_place);
                lemma_expands_alike(q, t, of, s, expands);
            }
            assert(carries(k, from, k1, was, q, t, u));
            lemma_eased_at(k, from, from, k1, was, set, k1, mid, q, t, u);
            lemma_applied_at(ordered, k, from, k1, mid, after, r, of, stages, s, expands, q, w, t);
        }
        reveal(covers_applied_in_place);
    }
}

} // verus!

/// The column's list is set in a column of its own, as the computed lists are, the expansion
/// reads that, and it goes again.
#[verus_verify]
#[verus_spec(r =>
    requires
        of.lists@.len() == 1,
        of.lists@[0].1 is None,
        of.index is None,
        of.limit is None,
        list_of(of.lists@[0].0) == Some(name@),
        name_of(of.lists@[0].0) == new@,
        forall|x: means::Term| #[trigger] says_term(read.formal(), x) ==> x == means::Term::Field(
            name@,
            None,
        ),
    ensures
        forall|rows: RowsSay| table.copies.keeps_none() && table.order@.len() == 0
            ==> #[trigger] is_applied_column(table, r, *of, name@, rows),
)]
pub(super) fn applied_column(
    table: Table,
    of: &Expand,
    name: &str,
    new: &str,
    read: Term,
) -> Table {
    proof_decl! { let ghost was = table; }
    let item = &of.lists[0].0;
    let lists = vec![(column_as(item, new, &as_hidden(new)), None)];
    let over = Expand {
        as_arrays: of.as_arrays,
        index: None,
        lists,
        limit: None,
        copied: of.copied,
        later: Vec::new(),
        shown: same_names(&of.shown),
    };
    let set = vec![(as_hidden(new), listed_column(read, name))];
    let pairs = vec![(as_hidden(new), new.to_owned())];
    let gone = vec![as_hidden(new)];
    proof_decl! { let ghost (sets, names) = (set@, gone@); }
    proof! {
        lemma_as_list(new@, new@);
        assert(hides_as(*of, 0) == as_list(new@));
        assert(makes(pairs@[0], over.lists@[0].0));
        assert(are_pairs(pairs@, over));
    }
    let plan = table.plan.map(set);
    let table = Table { plan, ..table };
    proof_decl! { let ghost first = table.plan.formal(); }
    proof_decl! { let ghost mid = table; }
    let table = spread(table, &over, pairs, Vec::new(), None);
    proof_decl! { let ghost (second, spread_to) = (table.plan.formal(), table); }
    let plan = table.plan.without(gone);
    let r = Table { plan, ..table };
    proof! {
        assert forall|rows: RowsSay| was.copies.keeps_none() && was.order@.len() == 0
            implies #[trigger] is_applied_column(was, r, *of, name@, rows) by {
            reveal_with_fuel(casts_in, 2);
            assert(are_casts(Seq::empty(), over, rows, 1));
            // What `spread` says of the walk is asked by this name.
            assert(is_spread(mid, spread_to, over, rows));
            assert(names.map_values(|n: String| n@) =~= all_hidden(*of));
            assert(is_applied_by(was, r, *of, over, sets, names, first, second, name@, rows));
        }
    }
    r
}

/// The pairs of the one list of an `mv-apply` that is expanded where it is, as `mv-expand`
/// expands it: a `dynamic` column that has its lists, under its own name or a new one, with no
/// number, no limit and no type.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(pairs) ==> are_plain_lists(known(table.columns@), *of) && are_pairs(
            pairs@,
            *of,
        ) && of.index is None,
)]
pub(super) fn direct_column(table: &Table, of: &Expand) -> Option<Vec<(String, String)>> {
    if of.lists.len() != 1 || of.lists[0].1.is_some() {
        return None;
    }
    let (Gives::Unnamed(e) | Gives::Named(_, Some(e))) = &of.lists[0].0.gives else {
        return None;
    };
    let Says::Name(one) = &e.says else {
        return None;
    };
    let name = one.text.as_str();
    if of.index.is_none() && of.limit.is_none() && !table.open && has_as_it_came(table, name) {
        lists_by_name(table, of)
    } else {
        None
    }
}

/// Whether a column has its lists and is no copy, under the name that a module has.
// unproved(pending #5243): the proof takes either answer, so nothing is said of it
#[verus_verify(external_body)]
fn has_as_it_came(table: &Table, name: &str) -> bool {
    table.copies.has_list(name) && table.copies.source(name) == name && stored(name) == name
}

/// Whether any name of the query is of something that reads the rows around one.
// unproved(pending #5243): a `BTreeSet<String>` has no view by its texts
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == names_read_around(names_of_query(*names)),
)]
fn any_reads_around(names: &BTreeSet<String>) -> bool {
    names.iter().any(|name| reads_around(name))
}

/// Whether a condition holds a `*`.
// unproved(pending #5243): the walk recurs over a `Vec`, whose end is not proved here
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r == holds_star(*of),
)]
fn has_star(of: &Expr) -> bool {
    reads_all(of)
}

/// Whether every item has one name of its own.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (forall|i: int| 0 <= i < items@.len() ==> (#[trigger] items@[i]).gives is Named),
)]
fn all_named(items: &[Item]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= items@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] items@[k]).gives is Named,
        decreases items@.len() - i,
    ))]
    while i < items.len() {
        if !matches!(items[i].gives, Gives::Named(..)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether something of these stages reads the elements around one or every column: then the
/// walk of one element at a time is not that of the stages.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == reads_beyond_row(names_of_query(*names), stages@),
)]
pub(in crate::kql) fn reads_beyond(names: &BTreeSet<String>, stages: &[Stage]) -> bool {
    if any_reads_around(names) {
        return true;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            !names_read_around(names_of_query(*names)),
            forall|k: int| 0 <= k < i ==> !stage_reads_beyond(#[trigger] stages@[k]),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        let beyond = match &stages[i].is {
            Does::Where(Some(of)) => has_star(of),
            Does::Extend(items) | Does::Project(items) => !all_named(items),
            _ => false,
        };
        if beyond {
            proof! { assert(stage_reads_beyond(stages@[i as int])); }
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name is that of something that reads the rows around one.
pub(super) fn reads_around(name: &str) -> bool {
    matches!(name, "prev" | "next") || name.starts_with("row_")
}

/// Whether the stages do no more than `where` and `extend`.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == adds_only(stages@),
)]
pub(super) fn only_adds(stages: &[Stage]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stages@.len(),
            forall|k: int| 0 <= k < i ==> is_added(#[trigger] stages@[k]),
        decreases stages@.len() - i,
    ))]
    while i < stages.len() {
        if !matches!(stages[i].is, Does::Where(Some(_)) | Does::Extend(_)) {
            proof! { assert(!is_added(stages@[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

/// The name of the one list of such an `mv-apply`, and where the query writes it: a
/// `dynamic` column of a closed table by its name, which can be set in a column of its own.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some((name, new, _)) ==> of.lists@.len() == 1 && of.lists@[0].1 is None
            && of.index is None && of.limit is None && list_of(of.lists@[0].0) == Some(name@)
            && name_of(of.lists@[0].0) == new@,
        forall|q: Asked, t: Tabled|
            #![trigger covers_applied_list(q, t, *of)]
            covers_applied_list(q, t, *of) && t.columns == known(table.columns@) && t.open
                == table.open && !t.open ==> r is Some,
)]
fn own_list<'a>(table: &Table, of: &'a Expand) -> Option<(&'a str, &'a str, ByteSpan)> {
    if of.lists.len() != 1 || of.lists[0].1.is_some() || of.index.is_some() || of.limit.is_some() {
        return None;
    }
    if of.as_arrays || of.copied || table.open {
        return None;
    }
    let (e, renamed) = match &of.lists[0].0.gives {
        Gives::Unnamed(e) => (e, None),
        Gives::Named(new, Some(e)) => (e, Some(new.as_str())),
        _ => return None,
    };
    let Says::Name(one) = &e.says else {
        return None;
    };
    if !matches!(one.stands, Stands::Nothing) {
        return None;
    }
    let name = one.text.as_str();
    let new = match renamed {
        Some(new) => new,
        None => name,
    };
    let is_dynamic = matches!(table.find(name), Some(Type::Dyn));
    let module_name = stored(name);
    let module_new = stored(new);
    let hidden = as_hidden(new);
    let taken = table.find(&hidden).is_some();
    proof! { lemma_found_has(known(table.columns@), as_list(new@)); }
    if is_dynamic && same_text(&module_name, name) && same_text(&module_new, new) && !taken {
        Some((name, new, e.at))
    } else {
        None
    }
}

/// Whether two texts are one.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r == (a@ == b@),
)]
fn same_text(a: &String, b: &str) -> bool {
    let b = b.to_owned();
    *a == b
}

/// The name of the one list, where the walk takes it: `whole` and `found` are what
/// [`whole_value`] and [`own_list`] say of it.
#[verus_verify]
#[verus_spec(r =>
    requires
        whole == (meant_computed(known(table.columns@), *of) && is_whole_value(
            known(table.columns@),
            *of,
        ) && !table.open),
        found matches Some((name, new, _)) ==> of.lists@.len() == 1 && list_of(of.lists@[0].0)
            == Some(name@) && name_of(of.lists@[0].0) == new@,
        forall|q: Asked, t: Tabled|
            #![trigger covers_applied_list(q, t, *of)]
            covers_applied_list(q, t, *of) && t.columns == known(table.columns@) && t.open
                == table.open && !t.open ==> *found is Some,
    ensures
        names_list(*table, *of, match r { Some(new) => Some(new@), None => None }),
)]
fn name_taken<'a>(
    table: &Table,
    of: &'a Expand,
    whole: bool,
    found: &Option<(&'a str, &'a str, ByteSpan)>,
) -> Option<&'a str> {
    let r = match &of.lists {
        _ if whole => match of.lists.first() {
            Some((item, _)) => match &item.gives {
                Gives::Named(name, _) => Some(name.as_str()),
                _ => None,
            },
            None => None,
        },
        _ => match found {
            Some((_, new, _)) => Some(*new),
            None => None,
        },
    };
    proof! {
        reveal(names_list);
        assert forall|q: Asked, t: Tabled, s: Stage| #[trigger]
            covers_applied(q, t, s) && t.columns == known(table.columns@) && t.open == table.open && (
            s.is matches Does::Apply(x, _, _) && x == *of) implies r is Some && of.lists@.len() == 1
                && list_name(t, of.lists@[0].0) == Some(r->0@) by {
            lemma_covered_shape(q, t, s);
            if !whole {
                assert(is_list(t.columns, of.lists@[0]) || covers_applied_list(q, t, *of));
            }
        }
    }
    r
}

#[verus_verify]
impl Kql<'_> {
    /// That expansion, by the walk of `mv-expand`.
    #[verus_spec(r =>
        requires
            are_plain_lists(known(table.columns@), *of),
            are_pairs(pairs@, *of),
            of.limit is None,
            of.index is None,
        ensures
            forall|s: Stage| (s.is matches Does::Expand(x) && x == *of)
                ==> #[trigger] walks_stage(*self, table, *self, r, s),
    )]
    pub(super) fn applied_in_place(
        &self,
        table: Table,
        of: &Expand,
        pairs: Vec<(String, String)>,
    ) -> Table {
        proof_decl! { let ghost was = table; }
        let then = casts_of(self.s.followed(), of, &pairs);
        let r = spread(table, of, pairs, then, None);
        proof! {
            assert forall|s: Stage| (s.is matches Does::Expand(x) && x == *of)
                implies #[trigger] walks_stage(*self, was, *self, r, s) by {
                assert forall|t: Tabled| t.columns == known(was.columns@) implies #[trigger] placed(
                    t,
                    *of,
                    true,
                ) == *of by {
                    lemma_lists_once(known(was.columns@), t.columns, *of);
                }
                lemma_spread(*self, was, r, *of, s);
            }
        }
        r
    }

    /// The stages of an `mv-apply` that only add: each walked as a stage of a query is, with
    /// its place, and no order at the end.
    #[verus_spec(r =>
        requires
            adds_only(of@),
        ensures
            walks_stages(ordered, *old(self), table, *final(self), r, of@),
            final(self).s.large().len() >= old(self).s.large().len(),
        decreases of@,
    )]
    pub(super) fn stages_in_place(&mut self, of: &[Stage], table: Table, ordered: bool) -> Table {
        let mut made = table;
        let mut i = 0;
        proof! { lemma_no_stage(ordered, *self, made, of@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                adds_only(of@),
                i <= of@.len(),
                self.s.large().len() >= old(self).s.large().len(),
                walks_first(ordered, *old(self), table, *self, made, of@, i as nat),
            ensures
                i == of@.len() || self.work >= MOST_WORK,
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            // Nothing of such a module is kept, as in `stages`.
            if self.is_too_much() {
                break;
            }
            let at = self.s.place(of[i].at);
            proof_decl! { let ghost (was, before) = (*self, made); }
            // What was too large for a module stays so, whatever a stage does.
            let large = self.s.take_large();
            proof_decl! { let ghost clean = *self; }
            proof! { assert(is_added(of@[i as int])); }
            let next = self.added_stage(&of[i], made, ordered);
            proof_decl! { let ghost (done, bare) = (*self, next); }
            let placed = next.plan.at(at, self.s.via());
            proof_decl! { let ghost set = placed; }
            let plan = self.s.eased(placed);
            made = Table { plan, ..next };
            proof_decl! { let ghost eased = *self; }
            self.s.again_large(large);
            proof! {
                crate::kql::sourced::lemma_hand_kept(done, eased);
                lemma_eased(ordered, clean, before, before, done, bare, set, eased, made, of@[i as int]);
                reveal(so_far);
                lemma_one_more(
                    ordered, *old(self), table, was, before, clean, eased, *self, made, of@, i as nat,
                    false,
                );
            }
            i += 1;
        }
        proof_decl! { let ghost last = made; }
        let r = Self::without_order(made);
        proof! {
            lemma_stages_ended(ordered, *old(self), table, *self, last, r, of@, i as nat);
        }
        r
    }

    /// `mv-apply` of one list that only adds. A value that stands for all of a list is expanded
    /// as `mv-expand` expands it. A plain column of lists is expanded in place where it has its
    /// lists as it came, from a column of its own where not. Then the stages. The table is given
    /// back where it is none.
    #[expect(
        clippy::too_many_lines,
        clippy::manual_map,
        reason = "the proof blocks are most of it, and Verus knows nothing of what a closure gives"
    )]
    #[cfg_attr(
        target_pointer_width = "64",
        expect(
            clippy::result_large_err,
            reason = "the table is moved in, and moved back where it is none"
        )
    )]
    #[verus_spec(r =>
        with
            Ghost(whole): Ghost<Stage>,
        requires
            whole.is matches Does::Apply(x, then, _) && x == *of && then@ == stages@,
        ensures
            r matches Err(left) ==> left == table && *final(self) == *old(self),
            forall|s: Stage| (s.is matches Does::Apply(x, then, _) && x == *of && then@ == stages@)
                ==> #[trigger] walks_chosen(ordered, *old(self), table, *final(self), r, s),
        decreases whole, 5nat,
    )]
    pub(super) fn applied_chosen(
        &mut self,
        table: Table,
        of: &Expand,
        stages: &[Stage],
        at: ByteSpan,
        ordered: bool,
    ) -> Result<Table, Table> {
        proof_decl! {
            let ghost stage = whole;
            let ghost (k, from) = (*self, table);
            let ghost expands = Stage { is: Does::Expand(*of), at };
        }
        let found = own_list(&table, of);
        let adds = only_adds(stages);
        let (front, last) = if adds {
            (stages, None)
        } else {
            match ending_project(stages) {
                Some((front, items)) => (front, Some(items)),
                None => {
                    proof! {
                        lemma_none_chosen(ordered, k, from, *of, stages@);
                    }
                    return Err(table);
                }
            }
        };
        let whole = whole_value(&table, of);
        let name = name_taken(&table, of, whole, &found);
        let beside = match (last, name) {
            (None, _) => name.is_some(),
            (Some(items), Some(new)) => {
                !table.open
                    && table.copies.is_clear()
                    && are_new(items)
                    && only_new(front)
                    && beside_fits(&table, front, items, new)
            }
            (Some(_), None) => false,
        };
        if !beside {
            proof! {
                let (items, new) = (
                    match last { Some(items) => Some(items@), None => None },
                    match name { Some(new) => Some(new@), None => None },
                );
                lemma_none_beside(ordered, k, from, *of, stages@, items, new);
            }
            return Err(table);
        }
        let bare = if whole {
            let bare = self.computed(table, of);
            proof! { assert(walks_stage(k, from, *self, bare, expands)); }
            bare
        } else if let Some((name, new, written)) = found {
            match direct_column(&table, of) {
                Some(pairs) => {
                    let bare = self.applied_in_place(table, of, pairs);
                    proof! { assert(walks_stage(k, from, k, bare, expands)); }
                    bare
                }
                None => {
                    let field = Term::field(name, None);
                    proof_decl! { let ghost plain = field.formal(); }
                    let read = field.at(self.s.place(written), self.s.via());
                    proof! {
                        assert forall|x: means::Term| #[trigger] says_term(read.formal(), x) implies x
                            == means::Term::Field(name@, None) by {
                            lemma_dressed_term(read.formal(), plain, x);
                        }
                    }
                    let bare = applied_column(table, of, name, new, read);
                    proof! { lemma_applied_column_walk(k, from, bare, expands, *of); }
                    bare
                }
            }
        } else {
            return Err(table);
        };
        proof_decl! { let ghost (k1, was) = (*self, bare); }
        let plan = bare.plan.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost set = plan; }
        let mid = Table { plan, ..bare };
        if let (Some(items), Some(new)) = (last, name) {
            let written = stages[stages.len() - 1].at;
            proof! { lemma_new_adds(front@); }
            proof_with! { Ghost(stage) }
            let r = self.projected_in_place(front, items, new, written, mid, ordered);
            proof! {
                lemma_chosen_expands(k, from, k1, was, *of, stages@, expands);
                lemma_chosen_projected(
                    ordered, k, from, k1, was, set, mid, *self, r, *of, stages@, front@, items@, new@,
                );
            }
            return Ok(r);
        }
        proof! { assert(adds); }
        let r = self.stages_in_place(stages, mid, ordered);
        proof! {
            lemma_chosen_adds(
                ordered, k, from, k1, was, set, mid, *self, r, *of, stages@, expands,
            );
        }
        Ok(r)
    }
}

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;

    use std::collections::BTreeSet;

    use super::{any_reads_around, direct_column, has_star, own_list};
    use crate::form::Plan;
    use crate::kql::copies::Copies;
    use crate::kql::tree::{Expand, Expr, Gives, Item, Name, Says, Stands};
    use crate::kql::types::{Table, Type};

    /// `mv-apply` of the column of this name, with a number for each element or without one.
    fn of(name: &str, index: Option<&str>) -> Expand {
        let at = ByteSpan::new(0, 0);
        let name = Name {
            text: name.to_owned(),
            at,
            stands: Stands::Nothing,
        };
        let says = Says::Name(name);
        let expr = Expr {
            at,
            outer: at,
            says,
        };
        let item = Item {
            at,
            gives: Gives::Unnamed(expr),
        };
        Expand {
            as_arrays: false,
            index: index.map(str::to_owned),
            lists: vec![(item, None)],
            limit: None,
            copied: false,
            later: Vec::new(),
            shown: BTreeSet::new(),
        }
    }

    /// A column that is as the source has it is expanded where it is. One that has no list, a
    /// numbered expansion and one of a table that may have other columns are not.
    #[test]
    fn a_column_as_it_came_is_expanded_where_it_is() {
        let table = |open| {
            let columns = vec![("d".to_owned(), Type::Dyn)];
            let plan = Plan::reference("T", vec!["d".to_owned()]);
            let mut table = Table::new(plan, columns, open);
            table.copies = Copies::of_source();
            table
        };
        let pairs = direct_column(&table(false), &of("d", None)).expect("the column as it is");
        assert_eq!(pairs, [("d".to_owned(), "d".to_owned())]);
        assert!(direct_column(&table(false), &of("d", Some("i"))).is_none());
        assert!(direct_column(&table(true), &of("d", None)).is_none());
        let mut set = table(false);
        set.set("d", Type::Dyn);
        assert!(direct_column(&set, &of("d", None)).is_none());
    }

    /// The one list of a closed table, under its own name or a new one, where nothing has the
    /// name it is set under for the while.
    #[test]
    fn a_column_is_taken_under_its_name_or_a_new_one() {
        let table = |columns: &[&str], open| {
            let columns: Vec<_> = columns
                .iter()
                .map(|&name| (name.to_owned(), Type::Dyn))
                .collect();
            let names = columns.iter().map(|(name, _)| name.clone()).collect();
            Table::new(Plan::reference("T", names), columns, open)
        };
        let renamed = |new: &str| {
            let mut renamed = of("d", None);
            let item = &mut renamed.lists[0].0;
            if let Gives::Unnamed(e) =
                std::mem::replace(&mut item.gives, Gives::Several(Vec::new(), None))
            {
                item.gives = Gives::Named(new.to_owned(), Some(e));
            }
            renamed
        };
        let taken = |table: &Table, of: &Expand| {
            own_list(table, of).map(|(name, new, _)| (name.to_owned(), new.to_owned()))
        };
        let both = |name: &str, new: &str| Some((name.to_owned(), new.to_owned()));
        let plain = table(&["d"], false);
        assert_eq!(taken(&plain, &of("d", None)), both("d", "d"));
        assert_eq!(taken(&plain, &renamed("x")), both("d", "x"));
        assert_eq!(
            taken(&table(&["d", "x"], false), &renamed("x")),
            both("d", "x")
        );
        assert_eq!(taken(&table(&["d", "list::x"], false), &renamed("x")), None);
        assert_eq!(taken(&table(&["d"], true), &renamed("x")), None);
        assert_eq!(taken(&table(&["e"], false), &renamed("x")), None);
        // Where the column has its lists as they came, a new name changes nothing of that.
        let mut plain = plain;
        plain.copies = Copies::of_source();
        let pairs = direct_column(&plain, &renamed("x")).expect("the column as it is");
        assert_eq!(pairs, [("d".to_owned(), "x".to_owned())]);
    }

    /// `prev`, `next` and the functions of `row_`, but a column of such a name as well.
    #[test]
    fn a_name_that_may_read_the_rows_around_is_found() {
        let read = |names: &[&str]| {
            let names: BTreeSet<String> = names.iter().map(|&one| one.to_owned()).collect();
            any_reads_around(&names)
        };
        for name in ["prev", "next", "row_number", "row_id"] {
            assert!(read(&["T", name]), "{name}");
        }
        assert!(!read(&["T", "l", "row", "previous"]));
        assert!(!read(&[]));
    }

    /// A `*` is found wherever a condition may hold one.
    #[test]
    fn a_star_is_found_in_a_condition() {
        let at = ByteSpan::new(0, 0);
        let expr = |says| Expr {
            at,
            outer: at,
            says,
        };
        let name = |text: &str| {
            expr(Says::Name(Name {
                text: text.to_owned(),
                at,
                stands: Stands::Nothing,
            }))
        };
        let has = |left| {
            let (left, right) = (Box::new(left), Box::new(name("a")));
            expr(Says::Compare("has".to_owned(), left, right))
        };
        assert!(!has_star(&has(name("l"))));
        assert!(has_star(&has(expr(Says::Star))));
        let both = vec![name("b"), has(expr(Says::Star))];
        assert!(has_star(&expr(Says::Any(both))));
        assert!(!has_star(&expr(Says::All(vec![name("b"), has(name("l"))]))));
    }
}
