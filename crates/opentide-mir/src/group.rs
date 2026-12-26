//! `group`: "one row per combination of keys: the keys and the aggregates"
//! (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_group_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::plan;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Crumb, Env, Fate, Scope as Sees, Site, Stop, Table, Tuple, behind, each, each_row, shuffled,
    taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::group_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{
    Group, Groups, KeyedBy, RowKey, choices, different_keys, grouped_by, joined_by, keys_of,
    product, read_all, those, with_ints, with_row,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, aggs, keyed};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, aggregates, some_of};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::nth_term;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value as Means, over};
use opentide_semantics::words::{OnEmpty, PastGroups};

#[cfg(verus_keep_ghost)]
use crate::aggregates::{agg_names, to_columns};
use crate::aggregates::{all_over_rows, columns_of_aggs};
use crate::by_key::{grouped, how_keyed};
#[cfg(verus_keep_ghost)]
use crate::by_key::{is_how, lemma_key_values, to_groups};
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here};
use crate::given::{Ended, Given, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lacking, lemma_some_env};
use crate::grouping::Gathered;
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, are_rows, group_of, grouping_of, ints_of, within};
use crate::keyed::{all_again, all_with_ints};
use crate::module::Plan;
#[cfg(verus_keep_ghost)]
use crate::option::{chosen_if, limit_of_if};
use crate::option::{limit_if, word_if};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, is_node, is_table, lemma_node, makes};
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
use crate::scope::{Here, Scope};
#[cfg(verus_keep_ghost)]
use crate::scope::{bound_of, lemma_some_world, sides_of};
use crate::some_groups::{all_groups, events_behind, picked_groups, some_rows};
#[cfg(verus_keep_ghost)]
use crate::some_groups::{every_group, plain_of};
use crate::table::{Line, lay};
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of, paired};
use crate::terms::terms;
#[cfg(verus_keep_ghost)]
use crate::terms::{of_terms, to_values};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{
    aggregates_of, chosen, keyed_of, limit_of, module_of, names_of, plan_of, terms_of,
};

verus! {

/// What a `group` puts together, and what it gives for it.
#[cfg(verus_keep_ghost)]
pub ghost struct GroupBy {
    /// The columns of the keys.
    pub names: Seq<Text>,
    /// The keys.
    pub keys: means::Keyed,
    /// The aggregates.
    pub aggs: Seq<means::Aggregate>,
}

/// What a `group` does with its groups.
#[cfg(verus_keep_ghost)]
pub ghost struct Limits {
    /// The most groups.
    pub most: Option<means::Choice<nat>>,
    /// What those past the limit do.
    pub past: Option<means::Choice<PastGroups>>,
    /// Whether no input still gives a row.
    pub on_empty: Option<means::Choice<OnEmpty>>,
}

/// The columns of a group's key: "a `group` shows a whole number that fits an
/// `int` as that `int`".
pub open(crate) spec fn shown_keys(names: Seq<Text>, values: Seq<Means>) -> Record {
    Seq::new(names.len(), |c: int| (names[c], with_ints(values[c])))
}

/// The row of one group.
pub open(crate) spec fn group_row(
    f: World,
    of: GroupBy,
    table: Table,
    g: Group,
    k: nat,
    may_lack: bool,
    s: Sees,
) -> Fate<Table> {
    let here = s.part(2).part(k);
    let rows = if may_lack {
        some_of(f.env, here.site, g.rows)
    } else {
        g.rows
    };
    let values = if g.values.len() < of.names.len() && g.rows.len() == 1 {
        read_all(keyed(f, of.keys).terms, s.part(0).on(g.rows[0] as nat, table[g.rows[0]].row))
    } else {
        Ok(g.values)
    };
    match (values, aggregates(f.env, aggs(f, of.aggs), table, rows, s.part(3))) {
        (Err(stop), _) => Err(stop),
        (_, Err(stop)) => Err(stop),
        (Ok(values), Ok(more)) => Ok(
            seq![
                Tuple {
                    row: over(over(Seq::empty(), shown_keys(of.names, values)), more),
                    behind: behind(those(table, rows)),
                },
            ],
        ),
    }
}

/// The rows of some groups.
pub open(crate) spec fn of_groups(
    of: GroupBy,
    table: Table,
    kept: Seq<Group>,
    may_lack: bool,
) -> Family<Table> {
    |f: World, s: Sees| |k: int| group_row(f, of, table, kept[k], k as nat, may_lack, s.part(9))
}

/// The groups, and one without rows where no input still gives a row.
pub open(crate) spec fn with_empty(all: Seq<Group>, names: nat, on_empty: Option<OnEmpty>) -> Seq<
    Group,
> {
    if all.len() == 0 && names == 0 && on_empty == Some(OnEmpty::Row) {
        seq![Group { values: Seq::empty(), rows: Seq::empty() }]
    } else {
        all
    }
}

/// The groups that stay, and whether they may lack rows.
pub open(crate) spec fn staying(
    e: Env,
    site: Site,
    all: Seq<Group>,
    most: Option<nat>,
    past: Option<PastGroups>,
) -> (Seq<Group>, bool) {
    match most {
        Some(most) if most < all.len() => (
            shuffled(e, site, all).take(most as int),
            past == Some(PastGroups::Partial),
        ),
        _ => (all, false),
    }
}

/// The groups of a node.
pub open(crate) spec fn node_groups(
    f: World,
    names: nat,
    limits: Limits,
    found: Groups,
    s: Sees,
) -> (Seq<Group>, bool) {
    staying(
        f.env,
        s.part(9).site.at(Crumb::Part(1)),
        with_empty(every_group(found), names, taken_if(f.env, limits.on_empty)),
        taken_if(f.env, limits.most),
        taken_if(f.env, limits.past),
    )
}

/// A number that may be left out, to the definition.
pub open(crate) spec fn nat_if(n: Option<u64>) -> Option<nat> {
    match n {
        Some(n) => Some(n as nat),
        None => None,
    }
}

/// The parts of a `group`, to the definition.
pub open(crate) spec fn parts_of(p: Plan) -> (GroupBy, Limits) {
    match p {
        Plan::Group { names, keys, aggs, max_groups, past, on_empty, .. } => (
            GroupBy { names: names_of(names), keys: keyed_of(keys), aggs: aggregates_of(aggs) },
            Limits {
                most: limit_of_if(max_groups),
                past: chosen_if(past),
                on_empty: chosen_if(on_empty),
            },
        ),
        _ => arbitrary(),
    }
}

/// `group`.
pub open(crate) spec fn group_node(of: GroupBy, limits: Limits) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            nodes::group(
                f.env,
                rows,
                of.names,
                keyed(f, of.keys),
                aggs(f, of.aggs),
                taken_if(f.env, limits.most),
                taken_if(f.env, limits.past),
                taken_if(f.env, limits.on_empty),
                s.part(9),
            )
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_group_node(w: Here, at: Scope, p: means::Plan)
    ensures
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty }
            ==> is_node(
            w,
            at,
            p,
            *input,
            group_node(GroupBy { names, keys, aggs }, Limits { most: max_groups, past, on_empty }),
        ),
{
    if let means::Plan::Group { input, names, keys, aggs, max_groups, past, on_empty } = p {
        let of = GroupBy { names, keys, aggs };
        let limits = Limits { most: max_groups, past, on_empty };
        assert forall|f: World, s: Sees|
            is_here(w, at, f, s) implies #[trigger] opentide_semantics::meaning::table(f, p, s)
            == match opentide_semantics::meaning::table(f, *input, s.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => group_node(of, limits)(rows)(f, s),
        } by {
            group_is(f, p, s);
        }
    }
}

/// Its rows are those of its groups, one by one.
#[verifier::spinoff_prover]
proof fn lemma_group(f: World, of: GroupBy, limits: Limits, table: Table, s: Sees)
    ensures
        group_node(of, limits)(table)(f, s) == match grouped_by(
            keyed(f, of.keys),
            table,
            s.part(9).part(0),
            table.len(),
        ) {
            Err(stop) => Err(stop),
            Ok(found) => {
                let (kept, may_lack) = node_groups(f, of.names.len(), limits, found, s);
                each_row(kept.len(), of_groups(of, table, kept, may_lack)(f, s))
            },
        },
{
    reveal(nodes::group);
    broadcast use each_row_same;

    assert forall|values: Seq<Means>|
        Seq::new(of.names.len(), |c: int| (of.names[c], with_ints(values[c])))
            == #[trigger] shown_keys(of.names, values) by {
        assert(Seq::new(of.names.len(), |c: int| (of.names[c], with_ints(values[c])))
            =~= shown_keys(of.names, values));
    }
}

/// Whether a group has as many values as there are keys, or is a row that
/// stands alone, which has none.
pub open(crate) spec fn keyed_group(g: Group, n: nat) -> bool {
    g.values.len() == n || (g.values.len() == 0 && g.rows.len() == 1)
}

/// Whether each of some groups is.
pub open(crate) spec fn all_keyed(of: Seq<Group>, n: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> keyed_group(#[trigger] of[i], n)
}

/// Whether each group of those with a key has so many values.
spec fn groups_long(of: Seq<Group>, n: nat) -> bool {
    forall|i: int| 0 <= i < of.len() ==> (#[trigger] of[i]).values.len() == n
}

/// What is found for each of `n` numbers is `n` things.
proof fn lemma_as_long<T>(n: nat, f: spec_fn(int) -> Fate<T>)
    ensures
        each(n, f) matches Ok(of) ==> of.len() == n,
    decreases n,
{
    if n > 0 {
        lemma_as_long((n - 1) as nat, f);
    }
}

/// Lists of lists as long stay so, put end to end.
proof fn lemma_flat_long(all: Seq<Seq<Seq<Means>>>, n: nat)
    requires
        forall|i: int, j: int|
            0 <= i < all.len() && 0 <= j < all[i].len() ==> (#[trigger] all[i][j]).len() == n,
    ensures
        forall|k: int| 0 <= k < all.flatten().len() ==> (#[trigger] all.flatten()[k]).len() == n,
    decreases all.len(),
{
    if all.len() > 0 {
        let rest = all.drop_first();
        assert forall|i: int, j: int| 0 <= i < rest.len() && 0 <= j < rest[i].len() implies (
        #[trigger] rest[i][j]).len() == n by {
            assert(rest[i] == all[i + 1]);
        }
        lemma_flat_long(rest, n);
        let first = all.first();
        assert(all.flatten() == first + rest.flatten());
        assert forall|k: int| 0 <= k < all.flatten().len() implies (
        #[trigger] all.flatten()[k]).len() == n by {
            if k < first.len() {
                assert(all.flatten()[k] == all[0][k]);
            } else {
                assert(all.flatten()[k] == rest.flatten()[k - first.len()]);
            }
        }
    }
}

/// Each of the ways has a value of each column.
proof fn lemma_product_long(columns: Seq<Seq<Means>>)
    ensures
        forall|i: int|
            0 <= i < product(columns).len() ==> (#[trigger] product(columns)[i]).len()
                == columns.len(),
    decreases columns.len(),
{
    if columns.len() > 0 {
        let fronts = product(columns.drop_last());
        lemma_product_long(columns.drop_last());
        let last = columns.last();
        let each_front = |front: Seq<Means>| last.map_values(|v: Means| front.push(v));
        let all = fronts.map_values(each_front);
        assert forall|i: int, j: int| 0 <= i < all.len() && 0 <= j < all[i].len() implies (
        #[trigger] all[i][j]).len() == columns.len() by {
            assert(all[i][j] == fronts[i].push(last[j]));
        }
        lemma_flat_long(all, columns.len());
        assert(product(columns) == all.flatten());
    }
}

/// So does each of those that differ.
proof fn lemma_different_long(all: Seq<Seq<Means>>, n: nat)
    requires
        forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == n,
    ensures
        forall|i: int|
            0 <= i < different_keys(all).len() ==> (#[trigger] different_keys(all)[i]).len() == n,
    decreases all.len(),
{
    if all.len() > 0 {
        lemma_different_long(all.drop_last(), n);
        let before = different_keys(all.drop_last());
        assert(all.last() == all[all.len() - 1]);
        assert forall|i: int| 0 <= i < different_keys(all).len() implies (#[trigger] different_keys(
            all,
        )[i]).len() == n by {
            if i < before.len() {
                assert(different_keys(all)[i] == before[i]);
            } else {
                assert(different_keys(all)[i] == all.last());
            }
        }
    }
}

/// And each key of a row.
proof fn lemma_keys_long(by: KeyedBy, values: Seq<Means>)
    ensures
        forall|i: int|
            0 <= i < keys_of(by, values).len() ==> (#[trigger] keys_of(by, values)[i] matches Some(
                k,
            ) ==> k.len() == values.len()),
{
    let columns = values.map_values(|v: Means| choices(v, by.list));
    let ways = product(columns);
    lemma_product_long(columns);
    lemma_different_long(ways, values.len());
    let found = if by.list is Every {
        ways
    } else {
        different_keys(ways)
    };
    assert forall|i: int| 0 <= i < keys_of(by, values).len() implies (#[trigger] keys_of(
        by,
        values,
    )[i] matches Some(k) ==> k.len() == values.len()) by {
        if by.missing is Drop {
            let stays = |k: Seq<Means>| !opentide_semantics::keys::lacks(k);
            let kept = found.filter(stays);
            assert(kept.contains(kept[i]));
            found.lemma_filter_contains_rev(stays, kept[i]);
        }
    }
}

/// A row in the group of its key leaves each as long.
proof fn lemma_joined_long(groups: Seq<Group>, values: Seq<Means>, row: int, n: nat)
    requires
        groups_long(groups, n),
        values.len() == n,
    ensures
        groups_long(joined_by(groups, values, row), n),
    decreases groups.len(),
{
    if groups.len() > 0 {
        assert(groups.last() == groups[groups.len() - 1]);
        lemma_joined_long(groups.drop_last(), values, row, n);
    }
}

/// So does a row in the group of each of its keys.
proof fn lemma_with_row_long(g: Groups, keys: Seq<RowKey>, row: int, n: nat)
    requires
        groups_long(g.groups, n),
        forall|i: int|
            0 <= i < keys.len() ==> (#[trigger] keys[i] matches Some(k) ==> k.len() == n),
    ensures
        groups_long(with_row(g, keys, row).groups, n),
    decreases keys.len(),
{
    if keys.len() > 0 {
        assert(keys.last() == keys[keys.len() - 1]);
        lemma_with_row_long(g, keys.drop_last(), row, n);
        if let Some(values) = keys.last() {
            lemma_joined_long(with_row(g, keys.drop_last(), row).groups, values, row, n);
        }
    }
}

/// Each group of some rows by key has a value of each key term.
proof fn lemma_grouped_long(by: KeyedBy, rows: Table, s: Sees, k: nat)
    ensures
        grouped_by(by, rows, s, k) matches Ok(found) ==> groups_long(found.groups, by.terms.len()),
    decreases k,
{
    if k > 0 {
        let i = (k - 1) as nat;
        lemma_grouped_long(by, rows, s, i);
        let here = s.on(i, rows[i as int].row);
        lemma_as_long(by.terms.len(), |j: int| (by.terms[j])(here.part(j as nat)));
        if let Ok(before) = grouped_by(by, rows, s, i) {
            if let Ok(values) = read_all(by.terms, here) {
                lemma_keys_long(by, values);
                lemma_with_row_long(before, keys_of(by, values), i as int, by.terms.len());
            }
        }
    }
}

/// The groups that stay are some of them.
proof fn lemma_staying_keyed(
    e: Env,
    site: Site,
    all: Seq<Group>,
    most: Option<nat>,
    past: Option<PastGroups>,
    n: nat,
)
    requires
        all_keyed(all, n),
    ensures
        all_keyed(staying(e, site, all, most, past).0, n),
{
    let order = opentide_semantics::env::picked(e, site, all.len());
    assert(opentide_semantics::env::is_order(order, all.len()));
    if let Some(most) = most {
        if most < all.len() {
            let kept = staying(e, site, all, Some(most), past).0;
            assert forall|i: int| 0 <= i < kept.len() implies keyed_group(
                #[trigger] kept[i],
                n,
            ) by {
                assert(kept[i] == all[order[i]]);
            }
        }
    }
}

} // verus!

/// The groups that stay, and whether they may lack rows.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => (forall|n: int| all_within(all@, n) ==> #[trigger] all_within(r.0@, n))
                && forall|e: Env, site: Site| extends(e, given_by(*g)) ==> (plain_of(r.0@), r.1)
                == #[trigger] staying(
                e,
                site,
                with_empty(plain_of(all@), names as nat, on_empty),
                nat_if(most),
                past,
            ),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
fn groups_kept(
    g: &Given<'_>,
    all: Vec<Gathered>,
    names: usize,
    most: Option<u64>,
    past: Option<PastGroups>,
    on_empty: Option<OnEmpty>,
) -> Result<(Vec<Gathered>, bool), Ended> {
    let mut all = all;
    proof_decl! { let ghost was = all@; }
    proof! { assert(plain_of(was).len() == was.len()); }
    if all.is_empty() && names == 0 && matches!(on_empty, Some(OnEmpty::Row)) {
        let one = Gathered {
            values: Vec::new(),
            rows: Vec::new(),
        };
        proof! {
            assert(values_of(one.values) =~= Seq::empty());
            assert(ints_of(one.rows@) =~= Seq::empty());
        }
        all.push(one);
        proof! {
            assert(plain_of(all@) =~= seq![Group { values: Seq::empty(), rows: Seq::empty() }]);
        }
    }
    proof! {
        assert(plain_of(all@) == with_empty(plain_of(was), names as nat, on_empty));
        assert(plain_of(all@).len() == all@.len());
        assert forall|n: int| all_within(was, n) implies #[trigger] all_within(all@, n) by {}
    }
    match most {
        Some(most) if most < all.len() as u64 => {
            #[expect(clippy::cast_possible_truncation, reason = "it is below a length")]
            let kept = picked_groups(g, &all, most as usize)?;
            Ok((kept, matches!(past, Some(PastGroups::Partial))))
        }
        _ => Ok((all, false)),
    }
}

/// The values of a group's key: a row that stands alone has its own.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Group,
        are_rows(group.rows@, table@.len() as int),
        p matches Plan::Group { names, .. } && keyed_group(group_of(*group), names@.len()),
    ensures
        p matches Plan::Group { names, keys, .. } ==> {
            &&& r matches Ok(r) ==> r@.len() == names@.len()
            &&& forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) ==> agrees(
                *w,
                to_values(r),
                if group_of(*group).values.len() < names@.len() && group_of(*group).rows.len() == 1 {
                    read_all(
                        keyed(f, keyed_of(*keys)).terms,
                        s.part(9).part(0).on(
                            group_of(*group).rows[0] as nat,
                            lines_of(table@)[group_of(*group).rows[0]].row,
                        ),
                    )
                } else {
                    Ok(group_of(*group).values)
                },
            )
        },
    decreases w.left, *p, 5nat,
)]
fn key_values(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    group: &Gathered,
    at: Scope<'_>,
) -> Result<Vec<Value>, Ended> {
    let Plan::Group { names, keys, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        assert(names_of(*names).len() == names@.len());
        assert(terms_of(keys.terms).len() == keys.terms@.len());
        assert(group_of(*group).values.len() == group.values@.len());
        assert(group_of(*group).rows.len() == group.rows@.len());
    }
    let r = if group.values.len() < names.len() && group.rows.len() == 1 {
        let n = group.rows[0];
        let on = Scope {
            row: &table[n].row,
            ..at
        };
        let r = terms(w, &keys.terms, on);
        proof! {
            assert(lines_of(table@)[n as int] == line_of(table@[n as int]));
            assert(group_of(*group).rows[0] == n);
            assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
                *w,
                to_values(r),
                read_all(
                    keyed(f, keyed_of(*keys)).terms,
                    s.part(9).part(0).on(n as nat, record_of(table@[n as int].row)),
                ),
            ) by {
                let own = s.part(9).part(0).on(n as nat, record_of(table@[n as int].row));
                assert(is_here(*w, on, f, own));
                lemma_key_values(f, keyed_of(*keys), own);
                assert(agrees(
                    *w,
                    to_values(r),
                    each(keys.terms@.len(), of_terms(terms_of(keys.terms))(f, own)),
                ));
            }
        }
        r
    } else {
        Ok(all_again(&group.values))
    };
    match r {
        // As many names as keys: a module that is well has them.
        Ok(values) if values.len() != names.len() => Err(Ended::Lacks(Lacks::Module)),
        r => r,
    }
}

/// The row of one group.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Group { names, .. } && keyed_group(group_of(*group), names@.len()),
        are_rows(group.rows@, table@.len() as int),
    ensures
        p matches Plan::Group { names, keys, aggs, .. } ==> forall|f: World, s: Sees, k: nat|
            is_here(*w, at, f, s) ==> agrees(
                *w,
                to_table(r),
                #[trigger] group_row(
                    f,
                    GroupBy {
                        names: names_of(*names),
                        keys: keyed_of(*keys),
                        aggs: aggregates_of(*aggs),
                    },
                    lines_of(table@),
                    group_of(*group),
                    k,
                    may_lack,
                    s.part(9),
                ),
            ),
    decreases w.left, *p, 6nat,
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn one_group(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    group: &Gathered,
    may_lack: bool,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Group { names, aggs, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_group_opens(*w, *p);
    }
    let some = if may_lack {
        some_rows(w.env, &group.rows)?
    } else {
        group.rows.clone()
    };
    proof! { assert(are_rows(some@, table@.len() as int)); }
    let values = key_values(w, p, table, group, at);
    proof_decl! { let ghost first = to_values(values); }
    let more = all_over_rows(w, aggs, table, &some, at);
    proof_decl! { let ghost then = to_columns(agg_names(aggs@), more); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            then,
            aggregates(
                f.env,
                opentide_semantics::meaning::aggs(f, aggregates_of(*aggs)),
                lines_of(table@),
                ints_of(some@),
                s.part(9).part(3),
            ),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(3)));
        }
    }
    let (values, more) = match (values, more) {
        (Err(why), _) => return Err(why),
        (_, Err(why)) => return Err(why),
        (Ok(values), Ok(more)) => (values, more),
    };
    let mut row: Row = Vec::new();
    proof! {
        assert(record_of(row) =~= Seq::empty());
        assert(names_of(*names).len() == names@.len());
    }
    let shown = all_with_ints(&values);
    proof! {
        assert(values_of(values).len() == values@.len());
        assert(paired(names_of(*names), values_of(shown)) =~= shown_keys(
            names_of(*names), values_of(values)));
    }
    lay(&mut row, names, &shown);
    lay(&mut row, &columns_of_aggs(aggs), &more);
    let mut out: Vec<Line> = Vec::new();
    out.push(Line {
        row,
        behind: events_behind(table, &some, w.budget)?,
    });
    proof! { assert(lines_of(out@) =~= seq![line_of(out@[0])]); }
    Ok(out)
}

/// The rows of the groups that stay.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p matches Plan::Group { names, .. } && all_keyed(plain_of(kept@), names@.len()),
        all_within(kept@, table@.len() as int),
    ensures
        rows_give(
            *w,
            at,
            of_groups(parts_of(*p).0, lines_of(table@), plain_of(kept@), may_lack),
            kept@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 7nat,
)]
fn group_rows(
    w: &Here<'_>,
    p: &Plan,
    table: &Vec<Line>,
    kept: &Vec<Gathered>,
    may_lack: bool,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost each_one = of_groups(
            parts_of(*p).0, lines_of(table@), plain_of(kept@), may_lack);
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= kept@.len(),
            p matches Plan::Group { names, .. } && all_keyed(plain_of(kept@), names@.len()),
            all_within(kept@, table@.len() as int),
            each_one == of_groups(
                parts_of(*p).0, lines_of(table@), plain_of(kept@), may_lack),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases kept@.len() - i,
    ))]
    while i < kept.len() {
        proof! {
            assert(plain_of(kept@).len() == kept@.len());
            assert(plain_of(kept@)[i as int] == group_of(kept@[i as int]));
        }
        let made = one_group(w, p, table, &kept[i], may_lack, at);
        proof! {
            assert(plain_of(kept@)[i as int] == group_of(kept@[i as int]));
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(each_one(f, s)(i as int) == group_row(
                    f,
                    parts_of(*p).0,
                    lines_of(table@),
                    group_of(kept@[i as int]),
                    i as nat,
                    may_lack,
                    s.part(9),
                ));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(kept@.len()) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Group,
    ensures
        makes(*w, at, group_node(parts_of(*p).0, parts_of(*p).1), lines_of(rows@), r),
    decreases w.left, *p, 8nat,
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::too_many_lines, reason = "most of them are its proof")
)]
fn group_made(w: &Here<'_>, p: &Plan, rows: &Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Group {
        names,
        keys,
        max_groups,
        past,
        on_empty,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_group_opens(*w, *p);
    }
    let how = how_keyed(w, keys)?;
    let most = limit_if(w.env, max_groups)?;
    let past = word_if(w.env, past)?;
    let on_empty = word_if(w.env, on_empty)?;
    proof_decl! {
        let ghost (of, limits) = parts_of(*p);
        let ghost table = lines_of(rows@);
    }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies is_here(
            *w,
            at,
            f,
            s.part(9).part(0),
        ) by {}
    }
    let found = match grouped(w, keys, how, rows, at) {
        Ok(found) => found,
        Err(why) => {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    Err(why),
                    #[trigger] group_node(of, limits)(table)(f, s),
                ) by {
                    lemma_group(f, of, limits, table, s);
                    assert(is_here(*w, at, f, s.part(9).part(0)));
                }
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost parted = grouping_of(found); }
    let all = all_groups(found);
    proof_decl! { let ghost every = all@; }
    proof! {
        // The groups are those of the definition, in any world that is here.
        let n = names@.len();
        let f = lemma_some_world(*w);
        let s = Sees {
            row: record_of(*at.row),
            of: sides_of(*at.of),
            params: bound_of(*at.params),
            elements: bound_of(*at.elements),
            ..arbitrary::<Sees>()
        };
        assert(is_here(*w, at, f, s));
        let by = keyed(f, keyed_of(*keys));
        assert(agrees(
            *w,
            Ok::<Groups, Ended>(parted),
            grouped_by(by, lines_of(rows@), s, rows@.len()),
        ));
        lemma_key_values(f, keyed_of(*keys), s);
        lemma_grouped_long(by, lines_of(rows@), s, rows@.len());
        assert(names_of(*names).len() == names@.len());
        assert(terms_of(keys.terms).len() == keys.terms@.len());
        assert(by.terms.len() == n);
        assert(all_keyed(plain_of(every), n)) by {
            assert forall|i: int| 0 <= i < plain_of(every).len() implies keyed_group(
                #[trigger] plain_of(every)[i],
                n,
            ) by {
                let those_keyed = parted.groups;
                if i < those_keyed.len() {
                    assert(plain_of(every)[i] == those_keyed[i]);
                } else {
                    let alone = parted.alone[i - those_keyed.len()];
                    assert(plain_of(every)[i] == Group {
                        values: Seq::<Means>::empty(),
                        rows: seq![alone],
                    });
                }
            }
        }
    }
    let (kept, may_lack) = groups_kept(w.env, all, names.len(), most, past, on_empty)?;
    proof! {
        let n = names@.len();
        let e = lemma_some_env(*w.env.env);
        let site: Site = arbitrary();
        let given = with_empty(plain_of(every), n, on_empty);
        assert(all_keyed(given, n)) by {
            assert forall|i: int| 0 <= i < given.len() implies keyed_group(#[trigger] given[i], n) by {
                if !(plain_of(every).len() == 0 && n == 0 && on_empty == Some(OnEmpty::Row)) {
                    assert(given[i] == plain_of(every)[i]);
                }
            }
        }
        lemma_staying_keyed(e, site, given, nat_if(most), past, n);
        assert((plain_of(kept@), may_lack) == staying(e, site, given, nat_if(most), past));
    }
    let r = group_rows(w, p, rows, &kept, may_lack, at);
    proof! {
        assert(names_of(*names).len() == names@.len());
        assert(plain_of(kept@).len() == kept@.len());
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] group_node(of, limits)(table)(f, s),
        ) by {
            lemma_group(f, of, limits, table, s);
            assert(is_here(*w, at, f, s.part(9).part(0)));
            assert(extends(f.env, given_by(*w.env)));
            assert((plain_of(kept@), may_lack) == staying(
                f.env,
                s.part(9).site.at(Crumb::Part(1)),
                with_empty(plain_of(every), names@.len(), on_empty),
                nat_if(most),
                past,
            ));
            assert(node_groups(f, of.names.len(), limits, parted, s) == (
                plain_of(kept@),
                may_lack,
            ));
        }
    }
    r
}

/// "One row per combination of keys: the keys and the aggregates."
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Group,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 9nat,
)]
pub(crate) fn group(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Group { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_plan(module_of(*w.module), *p);
        lemma_group_node(*w, at, plan_of(*p));
    }
    proof_decl! { let ghost node = group_node(parts_of(*p).0, parts_of(*p).1); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(why) => {
            proof! {
                lemma_node(*w, at, plan_of(*p), plan_of(**input), node, Err(why), Err(why));
            }
            return Err(why);
        }
    };
    let r = group_made(w, p, &rows, at);
    proof! { lemma_node(*w, at, plan_of(*p), plan_of(**input), node, Ok(rows), r); }
    r
}
