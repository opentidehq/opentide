//! Which groups of rows stay, which of their rows are read, and the events
//! behind these (specs/mir.md, "Plans", `group`).

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Site, Table, behind, is_order, picked, shuffled};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Groups, those};
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::some_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;

use crate::given::{Ended, Environment, Lacks};
#[cfg(verus_keep_ghost)]
use crate::given::{given_of, lacking};
use crate::grouping::{Gathered, Grouping};
#[cfg(verus_keep_ghost)]
use crate::grouping::{all_within, are_rows, group_of, grouping_of, ints_of, within};
use crate::keyed::all_again;
#[cfg(verus_keep_ghost)]
use crate::picks::numbers_of;
use crate::picks::order;
use crate::table::Line;
#[cfg(verus_keep_ghost)]
use crate::table::{ids_of, line_of, lines_of};
#[cfg(verus_keep_ghost)]
use crate::value::values_of;

verus! {

/// Some groups, to the definition, as they stand.
pub open(crate) spec fn plain_of(of: Seq<Gathered>) -> Seq<Group> {
    of.map_values(|g: Gathered| group_of(g))
}

/// Every group: those with a key, and each row that stands alone.
pub open(crate) spec fn every_group(of: Groups) -> Seq<Group> {
    of.groups + of.alone.map_values(|i: int| Group { values: Seq::empty(), rows: seq![i] })
}

/// The same numbers are as low.
proof fn lemma_as_low(a: Seq<usize>, b: Seq<usize>, n: int)
    requires
        ints_of(a) == ints_of(b),
        are_rows(b, n),
    ensures
        are_rows(a, n),
{
    assert(ints_of(a).len() == a.len() && ints_of(b).len() == b.len());
    assert forall|j: int| 0 <= j < a.len() implies #[trigger] a[j] < n by {
        assert(ints_of(a)[j] == a[j] as int && ints_of(b)[j] == b[j] as int);
        assert(b[j] < n);
    }
}

/// An order of the first `n` numbers has each of them.
proof fn lemma_every(of: Seq<int>, n: nat, x: int)
    requires
        is_order(of, n),
        0 <= x < n,
    ensures
        of.contains(x),
{
    assert(of.no_duplicates());
    let all = vstd::set_lib::set_int_range(0, n as int);
    vstd::set_lib::lemma_int_range(0, n as int);
    of.unique_seq_to_set();
    assert(of.to_set().subset_of(all)) by {
        assert forall|y: int| #[trigger] of.to_set().contains(y) implies all.contains(y) by {
            let i = choose|i: int| 0 <= i < of.len() && of[i] == y;
        }
    }
    vstd::set_lib::lemma_subset_equality(of.to_set(), all);
    assert(all.contains(x));
}

} // verus!

/// Every group: those with a key, the last one first, and each row that
/// stands alone.
#[verus_spec(r =>
    ensures
        plain_of(r@) == every_group(grouping_of(of)),
        forall|n: int| within(of, n) ==> #[trigger] all_within(r@, n),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
pub(crate) fn all_groups(of: Grouping) -> Vec<Gathered> {
    let Grouping { groups, alone, .. } = of;
    let mut out: Vec<Gathered> = Vec::with_capacity(groups.len());
    let mut i = groups.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= groups@.len(),
            out@.len() == groups@.len() - i,
            forall|k: int| 0 <= k < out@.len() ==> group_of(#[trigger] out@[k]) == group_of(
                groups@[groups@.len() - 1 - k],
            ),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        out.push(Gathered {
            values: all_again(&groups[i].values),
            rows: groups[i].rows.clone(),
        });
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= alone@.len(),
            out@.len() == groups@.len() + k,
            forall|j: int| 0 <= j < groups@.len() ==> group_of(#[trigger] out@[j]) == group_of(
                groups@[groups@.len() - 1 - j],
            ),
            forall|j: int| groups@.len() <= j < out@.len() ==> group_of(#[trigger] out@[j]) == (
                Group { values: Seq::empty(), rows: seq![alone@[j - groups@.len()] as int] }),
        decreases alone@.len() - k,
    ))]
    while k < alone.len() {
        let mut rows: Vec<usize> = Vec::new();
        rows.push(alone[k]);
        let values = Vec::new();
        proof! {
            assert(ints_of(rows@) =~= seq![alone@[k as int] as int]);
            assert(values_of(values) =~= Seq::empty());
        }
        out.push(Gathered { values, rows });
        k += 1;
    }
    proof! {
        assert(plain_of(out@) =~= every_group(grouping_of(of)));
        assert forall|n: int| within(of, n) implies #[trigger] all_within(out@, n) by {
            assert forall|k: int| 0 <= k < out@.len() implies are_rows(#[trigger] out@[k].rows@, n) by {
                if k < groups@.len() {
                    let from = groups@[groups@.len() - 1 - k];
                    assert(group_of(out@[k]) == group_of(from));
                    lemma_as_low(out@[k].rows@, from.rows@, n);
                } else {
                    let own = seq![alone@[k - groups@.len()]];
                    assert(ints_of(own) =~= seq![own[0] as int]);
                    lemma_as_low(out@[k].rows@, own, n);
                }
            }
        }
    }
    out
}

/// The first groups, up to so many, in the order the engine picks.
#[verus_spec(r =>
    requires
        most <= all@.len(),
    ensures
        match r {
            Ok(r) => (forall|n: int| all_within(all@, n) ==> #[trigger] all_within(r@, n))
                && forall|e: Env, site: Site| extends(e, given_of(*g)) ==> plain_of(r@)
                == (#[trigger] shuffled(e, site, plain_of(all@))).take(most as int),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn picked_groups(
    g: &Environment,
    all: &Vec<Gathered>,
    most: usize,
) -> Result<Vec<Gathered>, Ended> {
    let picks = order(g, all.len())?;
    let mut out: Vec<Gathered> = Vec::with_capacity(most);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= most <= all@.len(),
            picks@.len() == all@.len(),
            forall|k: int| 0 <= k < all@.len() ==> #[trigger] picks@[k] < all@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> group_of(#[trigger] out@[k]) == group_of(
                all@[picks@[k] as int],
            ),
        decreases most - i,
    ))]
    while i < most {
        let one = &all[picks[i]];
        out.push(Gathered {
            values: all_again(&one.values),
            rows: one.rows.clone(),
        });
        i += 1;
    }
    proof! {
        assert forall|n: int| all_within(all@, n) implies #[trigger] all_within(out@, n) by {
            assert forall|k: int| 0 <= k < out@.len() implies are_rows(#[trigger] out@[k].rows@, n) by {
                let from = all@[picks@[k] as int];
                assert(are_rows(from.rows@, n));
                assert(group_of(out@[k]) == group_of(from));
                lemma_as_low(out@[k].rows@, from.rows@, n);
            }
        }
        assert forall|e: Env, site: Site| extends(e, given_of(*g)) implies plain_of(out@)
            == (#[trigger] shuffled(e, site, plain_of(all@))).take(most as int) by {
            assert(picked(e, site, all@.len()) == numbers_of(picks@));
            assert(plain_of(out@) =~= shuffled(e, site, plain_of(all@)).take(most as int));
        }
    }
    Ok(out)
}

/// Some of the rows, one or more, as the engine picks.
#[verus_spec(r =>
    ensures
        match r {
            Ok(r) => (forall|n: int| are_rows(rows@, n) ==> #[trigger] are_rows(r@, n))
                && forall|e: Env, site: Site| extends(e, given_of(*g)) ==> ints_of(r@)
                == #[trigger] some_of(e, site, ints_of(rows@)),
            Err(Ended::Lacks(what)) => lacking(*g, what),
            Err(_) => false,
        },
)]
pub(crate) fn some_rows(g: &Environment, rows: &Vec<usize>) -> Result<Vec<usize>, Ended> {
    let many = rows.len();
    if many == usize::MAX {
        return Err(Ended::Lacks(Lacks::Range));
    }
    let picks = order(g, many + 1)?;
    let mut out: Vec<usize> = Vec::with_capacity(many);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= picks@.len() == many + 1,
            many == rows@.len(),
            forall|k: int| 0 <= k <= many ==> #[trigger] picks@[k] <= many,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] picks@[k] != many && out@[k] == rows@[picks@[k] as int],
        ensures
            i <= many + 1,
            i <= many ==> picks@[i as int] == many,
        decreases picks@.len() - i,
    ))]
    while i < picks.len() {
        if picks[i] == many {
            break;
        }
        out.push(rows[picks[i]]);
        i += 1;
    }
    let r = if i == 0 { rows.clone() } else { out };
    proof! {
        let all = numbers_of(picks@);
        assert(is_order(all, (many + 1) as nat));
        lemma_every(all, (many + 1) as nat, many as int);
        let at = all.index_of(many as int);
        assert(all[at] == many);
        assert(picks@[at] == many);
        assert(at >= i);
        assert(i <= many);
        assert(all[i as int] == many);
        assert(at == i);
        assert forall|e: Env, site: Site| extends(e, given_of(*g)) implies ints_of(r@)
            == #[trigger] some_of(e, site, ints_of(rows@)) by {
            assert(picked(e, site, (many + 1) as nat) == all);
            if i > 0 {
                assert(ints_of(r@) =~= all.take(i as int).map_values(|k: int| ints_of(rows@)[k]));
            }
        }
        assert forall|n: int| are_rows(rows@, n) implies #[trigger] are_rows(r@, n) by {
            if i > 0 {
                assert forall|k: int| 0 <= k < r@.len() implies #[trigger] r@[k] < n by {
                    assert(picks@[k] != many);
                    assert(rows@[picks@[k] as int] < n);
                }
            }
        }
    }
    Ok(r)
}

/// The events behind some rows of a table.
#[verus_spec(r =>
    requires
        are_rows(rows@, table@.len() as int),
    ensures
        ids_of(r@) == behind(those(lines_of(table@), ints_of(rows@))),
)]
pub(crate) fn events_behind(table: &Vec<Line>, rows: &Vec<usize>) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(rows.len());
    let mut i: usize = 0;
    proof_decl! { let ghost all = those(lines_of(table@), ints_of(rows@)); }
    proof! { assert(all.take(0).len() == 0); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= rows@.len(),
            are_rows(rows@, table@.len() as int),
            all == those(lines_of(table@), ints_of(rows@)),
            all.len() == rows@.len(),
            ids_of(out@) == behind(all.take(i as int)),
        decreases rows@.len() - i,
    ))]
    while i < rows.len() {
        let one = &table[rows[i]];
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(ints_of(rows@)[i as int] == rows@[i as int]);
            assert(all.take(i + 1).last() == line_of(table@[rows@[i as int] as int]));
        }
        add_ids(&mut out, &one.behind);
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// Adds some identities to others.
#[verus_spec(
    ensures
        ids_of(final(to)@) == ids_of(old(to)@).union(ids_of(more@)),
)]
pub(crate) fn add_ids(to: &mut Vec<String>, more: &Vec<String>) {
    let mut i: usize = 0;
    proof! {
        assert(more@.take(0).len() == 0);
        assert(ids_of(to@) =~= ids_of(to@).union(ids_of(more@.take(0))));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= more@.len(),
            ids_of(to@) == ids_of(old(to)@).union(ids_of(more@.take(i as int))),
        decreases more@.len() - i,
    ))]
    while i < more.len() {
        proof_decl! { let ghost was = to@; }
        to.push(more[i].clone());
        proof! {
            assert(to@.drop_last() =~= was);
            assert(more@.take(i + 1).drop_last() =~= more@.take(i as int));
            assert(ids_of(to@) =~= ids_of(old(to)@).union(ids_of(more@.take(i + 1))));
        }
        i += 1;
    }
    proof! { assert(more@.take(i as int) =~= more@); }
}
