//! The rows of a table by key (specs/mir.md, "Keys, order and frames").

use std::cmp::Ordering;

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{Group, Groups, RowKey, as_keys, joined_by, with_row};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, keys};

#[cfg(verus_keep_ghost)]
use crate::double::ordering;
use crate::key_order::stand_keys;
#[cfg(verus_keep_ghost)]
use crate::key_order::{lemma_whole, whole};
use crate::keyed::all_again;
#[cfg(verus_keep_ghost)]
use crate::keyed::{row_key_of, row_keys_of};
use crate::sorted_keys::{Keys, place_of};
#[cfg(verus_keep_ghost)]
use crate::sorted_keys::{lemma_alone, lemma_more_sorted, sorts};
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::values_of;

/// Rows with one key.
#[verus_verify]
pub(crate) struct Gathered {
    /// The key's values.
    pub(crate) values: Vec<Value>,
    /// The numbers of its rows.
    pub(crate) rows: Vec<usize>,
}

/// The rows of a table by key.
#[verus_verify]
pub(crate) struct Grouping {
    /// Those that are together. The definition puts a new group first; here it
    /// is last.
    pub(crate) groups: Vec<Gathered>,
    /// Those that stand alone.
    pub(crate) alone: Vec<usize>,
    /// The numbers of the groups by key, the least first, to find one without
    /// a look at each.
    pub(crate) sorted: Vec<usize>,
}

verus! {

impl Keys for Vec<Gathered> {
    type One = Vec<Value>;

    open(crate) spec fn keys(&self) -> Seq<Key> {
        keys_of_groups(self@)
    }

    open(crate) spec fn key(one: &Vec<Value>) -> Key {
        whole(*one)
    }

    fn stands(&self, i: usize, one: &Vec<Value>) -> (r: Ordering) {
        stand_keys(&self[i].values, one)
    }
}

/// The key of each group.
pub open(crate) spec fn keys_of_groups(of: Seq<Gathered>) -> Seq<Key> {
    of.map_values(|g: Gathered| whole(g.values))
}

/// Whether the groups can be found by their sorted numbers.
pub open(crate) spec fn findable(of: Grouping) -> bool {
    sorts(of.sorted@, keys_of_groups(of.groups@))
}

/// The numbers of some rows.
pub open(crate) spec fn ints_of(rows: Seq<usize>) -> Seq<int> {
    rows.map_values(|row: usize| row as int)
}

/// A group, to the definition.
pub open(crate) spec fn group_of(of: Gathered) -> Group {
    Group { values: values_of(of.values), rows: ints_of(of.rows@) }
}

/// Some groups, to the definition: the last one first.
pub open(crate) spec fn groups_of(of: Seq<Gathered>) -> Seq<Group> {
    Seq::new(of.len(), |i: int| group_of(of[of.len() - 1 - i]))
}

/// The rows by key, to the definition.
pub open(crate) spec fn grouping_of(of: Grouping) -> Groups {
    Groups { groups: groups_of(of.groups@), alone: ints_of(of.alone@) }
}

/// Whether every row is one of the first `n`.
pub open(crate) spec fn are_rows(rows: Seq<usize>, n: int) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> #[trigger] rows[k] < n
}

/// Whether they are, in each of some groups.
pub open(crate) spec fn all_within(of: Seq<Gathered>, n: int) -> bool {
    forall|i: int| 0 <= i < of.len() ==> are_rows(#[trigger] of[i].rows@, n)
}

/// Whether they are, all of them.
pub open(crate) spec fn within(of: Grouping, n: int) -> bool {
    are_rows(of.alone@, n) && all_within(of.groups@, n)
}

/// A row goes to the last group of its key.
proof fn lemma_joins(
    groups: Seq<Group>,
    values: Seq<opentide_semantics::value::Value>,
    row: int,
    j: int,
)
    requires
        0 <= j < groups.len(),
        as_keys(groups[j].values) == as_keys(values),
        forall|i: int|
            j < i < groups.len() ==> as_keys(#[trigger] groups[i].values) != as_keys(values),
    ensures
        joined_by(groups, values, row) == groups.update(
            j,
            Group { rows: groups[j].rows.push(row), ..groups[j] },
        ),
    decreases groups.len(),
{
    let new = Group { rows: groups[j].rows.push(row), ..groups[j] };
    if j == groups.len() - 1 {
        assert(groups.drop_last().push(new) =~= groups.update(j, new));
    } else {
        lemma_joins(groups.drop_last(), values, row, j);
        assert(groups.drop_last().update(j, new).push(groups.last()) =~= groups.update(j, new));
    }
}

/// A row whose key no group has starts one, before the others.
proof fn lemma_starts(groups: Seq<Group>, values: Seq<opentide_semantics::value::Value>, row: int)
    requires
        forall|i: int|
            0 <= i < groups.len() ==> as_keys(#[trigger] groups[i].values) != as_keys(values),
    ensures
        joined_by(groups, values, row) == seq![Group { values, rows: seq![row] }] + groups,
    decreases groups.len(),
{
    let new = seq![Group { values, rows: seq![row] }];
    if groups.len() == 0 {
        assert(new + groups =~= new);
    } else {
        lemma_starts(groups.drop_last(), values, row);
        assert((new + groups.drop_last()).push(groups.last()) =~= new + groups);
    }
}

} // verus!

/// No rows yet.
#[verus_spec(r =>
    ensures
        grouping_of(r) == (Groups { groups: Seq::empty(), alone: Seq::empty() }),
        within(r, 0),
        findable(r),
)]
pub(crate) fn no_groups() -> Grouping {
    let r = Grouping {
        groups: Vec::new(),
        alone: Vec::new(),
        sorted: Vec::new(),
    };
    proof! {
        assert(groups_of(r.groups@) =~= Seq::empty());
        assert(ints_of(r.alone@) =~= Seq::empty());
    }
    r
}

/// Puts a row in the group of a key.
#[verus_spec(
    requires
        sorts(old(sorted)@, keys_of_groups(old(groups)@)),
    ensures
        groups_of(final(groups)@) == joined_by(groups_of(old(groups)@), values_of(*values), row as int),
        forall|n: int| row < n && all_within(old(groups)@, n) ==> #[trigger] all_within(final(groups)@, n),
        sorts(final(sorted)@, keys_of_groups(final(groups)@)),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn join_group(
    groups: &mut Vec<Gathered>,
    sorted: &mut Vec<usize>,
    values: &Vec<Value>,
    row: usize,
) {
    proof_decl! {
        let ghost was = groups@;
        let ghost before = groups_of(was);
        let ghost key = values_of(*values);
    }
    let count = groups.len();
    let (place, found) = place_of(sorted, groups, values);
    proof! {
        assert forall|k: int| 0 <= k < before.len() implies #[trigger] before[k] == group_of(
            was[was.len() - 1 - k]) by {}
        assert forall|k: int| 0 <= k < before.len() && (found ==> k != was.len() - 1 - sorted@[place as int])
            implies as_keys(#[trigger] before[k].values) != as_keys(key) by {
            let g = was.len() - 1 - k;
            lemma_alone(sorted@, keys_of_groups(was), whole(*values), place as int, found, g);
            lemma_whole(was[g].values, *values);
        }
    }
    if found {
        let i = sorted[place];
        groups[i].rows.push(row);
        proof! {
            let j = was.len() - 1 - i;
            lemma_whole(was[i as int].values, *values);
            lemma_joins(before, key, row as int, j);
            assert(ints_of(groups@[i as int].rows@) =~= ints_of(was[i as int].rows@).push(row as int));
            assert(groups_of(groups@) =~= joined_by(before, key, row as int));
            assert(keys_of_groups(groups@) =~= keys_of_groups(was));
        }
    } else {
        let mut rows: Vec<usize> = Vec::new();
        rows.push(row);
        proof! { assert(ints_of(rows@) =~= seq![row as int]); }
        let new = Gathered {
            values: all_again(values),
            rows,
        };
        proof! {
            assert(values_of(new.values) == key);
            lemma_whole(new.values, *values);
            lemma_more_sorted(sorted@, keys_of_groups(was), whole(*values), place as int);
            assert(keys_of_groups(was.push(new)) =~= keys_of_groups(was).push(whole(*values)));
        }
        sorted.insert(place, count);
        groups.push(new);
        proof! {
            lemma_starts(before, key, row as int);
            assert(groups_of(groups@) =~= joined_by(before, key, row as int));
        }
    }
}

/// Puts a row in the group of each of its keys.
#[verus_spec(
    requires
        findable(*old(to)),
    ensures
        findable(*final(to)),
        grouping_of(*final(to)) == with_row(grouping_of(*old(to)), row_keys_of(keys@), row as int),
        forall|n: int| row < n && within(*old(to), n) ==> #[trigger] within(*final(to), n),
)]
pub(crate) fn add_row(to: &mut Grouping, keys: &Vec<Option<Vec<Value>>>, row: usize) {
    let mut i: usize = 0;
    proof_decl! {
        let ghost was = grouping_of(*to);
        let ghost all = row_keys_of(keys@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            all == row_keys_of(keys@),
            was == grouping_of(*old(to)),
            findable(*to),
            grouping_of(*to) == with_row(was, all.take(i as int), row as int),
            forall|n: int| row < n && within(*old(to), n) ==> #[trigger] within(*to, n),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        proof_decl! { let ghost before = *to; }
        proof! {
            assert(all.take(i + 1).drop_last() =~= all.take(i as int));
            assert(all.take(i + 1).last() == row_key_of(keys@[i as int]));
        }
        match &keys[i] {
            None => {
                proof_decl! { let ghost alone = to.alone@; }
                to.alone.push(row);
                proof! {
                    assert(ints_of(to.alone@) =~= ints_of(alone).push(row as int));
                }
            }
            Some(values) => join_group(&mut to.groups, &mut to.sorted, values, row),
        }
        proof! {
            assert forall|n: int| row < n && within(*old(to), n) implies #[trigger] within(*to, n) by {
                assert(within(before, n));
                assert(all_within(to.groups@, n));
            }
        }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
}
