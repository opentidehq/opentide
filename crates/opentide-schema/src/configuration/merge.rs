//! The merge of configuration layers ([`merge_layers`]): a table
//! merges into a table key by key, and every other value (a scalar, an array,
//! an array of tables) replaces what was there. A key new to the table is
//! added after the others, a replaced key keeps its place.

use serde_json::{Map, Value as Json};

use vstd::prelude::*;

use crate::from_node::Visits;
use crate::tree::{BuildError, Builder, Entry, Node, NodeRef, Value};

mod fold;
/// Whether `a` and `b` are the same bytes.
#[verus_spec(r => ensures r == (a@ == b@))]
fn bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// The group of an entry that no group holds: it is left out.
#[verus_verify]
pub(crate) const SKIP: usize = usize::MAX;

/// The first of the `count` groups whose name is `name`: `SKIP` when none is.
/// `lead[g]` is the entry that opens group `g`.
#[verus_spec(r =>
    requires
        count <= lead@.len(),
        forall|h: int| 0 <= h < count ==> #[trigger] lead@[h] < names@.len(),
    ensures
        r == SKIP ==> forall|h: int|
            0 <= h < count ==> name_at(names@, #[trigger] lead@[h] as int) != Some(name@),
        r != SKIP ==> r < count && name_at(names@, lead@[r as int] as int) == Some(name@),
        r != SKIP ==> forall|h: int|
            0 <= h < r ==> name_at(names@, #[trigger] lead@[h] as int) != Some(name@),
)]
fn find_group(names: &[Option<&[u8]>], lead: &[usize], count: usize, name: &[u8]) -> usize {
    let mut g = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g <= count,
            count <= lead@.len(),
            forall|h: int| 0 <= h < count ==> #[trigger] lead@[h] < names@.len(),
            forall|h: int| 0 <= h < g ==> name_at(names@, #[trigger] lead@[h] as int) != Some(name@),
        decreases count - g,
    ))]
    while g < count {
        let same = match names[lead[g]] {
            Some(other) => bytes_eq(name, other),
            None => false,
        };
        if same {
            return g;
        }
        g += 1;
    }
    SKIP
}

/// Which key each entry belongs to: the first `base_len` entries are the base
/// table's, every one a key of its own (a duplicate or a key that is not a
/// string too), then the entries of the layers merged onto it; one of those
/// joins the first key with its name, or is a new key, and is left out
/// ([`SKIP`]) when its key is not a string.
///
/// Writes each entry's group into `group_of`, and, for each group in order,
/// the entry that opened it into `lead`; returns the number of groups. Both
/// slices have a place for every entry (the caller's: a merge's one heap
/// scratch area, which every level of it shares).
///
/// Proved (the documented order of a merge: "a key new to the table is added
/// after the others, a replaced key keeps its place"):
///
/// - the groups are in first-appearance order: `lead` is strictly increasing,
///   and an entry's group is opened by it or an entry before it;
/// - every entry of the base opens a group of its own;
/// - an entry after the base without a name is left out, and one with a name
///   joins the first group whose name it is, so its key keeps that group's
///   place; it opens a new group only when no group has its name.
#[verus_spec(count =>
    requires
        old(group_of)@.len() == names@.len(),
        old(lead)@.len() == names@.len(),
    ensures
        final(group_of)@.len() == names@.len(),
        final(lead)@.len() == names@.len(),
        count <= names@.len(),
        forall|g: int| 0 <= g < count ==> #[trigger] final(lead)@[g] < names@.len(),
        forall|g: int, h: int|
            0 <= g < h < count ==> #[trigger] final(lead)@[g] < #[trigger] final(lead)@[h],
        forall|g: int| 0 <= g < count ==> final(group_of)@[#[trigger] final(lead)@[g] as int] == g,
        forall|j: int|
            0 <= j < names@.len() ==> #[trigger] placed(final(group_of)@, final(lead)@, count as int, j),
        forall|j: int|
            0 <= j < names@.len() && j < base_len ==> #[trigger] own_group(
                final(group_of)@,
                final(lead)@,
                j,
            ),
        forall|j: int|
            base_len <= j < names@.len() && name_at(names@, j) is None ==> #[trigger] final(group_of)@[j]
                == SKIP,
        forall|j: int|
            base_len <= j < names@.len() && name_at(names@, j) is Some ==> #[trigger] joins_first(
                names@,
                final(group_of)@,
                final(lead)@,
                count as int,
                j,
            ),
)]
pub(crate) fn group_keys(
    names: &[Option<&[u8]>],
    base_len: usize,
    group_of: &mut [usize],
    lead: &mut [usize],
) -> usize {
    let n = names.len();
    let mut count: usize = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == names@.len(),
            group_of@.len() == n,
            lead@.len() == n,
            count <= i,
            i <= base_len ==> count == i,
            i > base_len ==> count >= base_len,
            forall|g: int| 0 <= g < count ==> #[trigger] lead@[g] < i,
            forall|g: int, h: int| 0 <= g < h < count ==> #[trigger] lead@[g] < #[trigger] lead@[h],
            forall|g: int| 0 <= g < count ==> group_of@[#[trigger] lead@[g] as int] == g,
            forall|j: int| 0 <= j < i ==> #[trigger] placed(group_of@, lead@, count as int, j),
            forall|j: int| 0 <= j < i && j < base_len ==> #[trigger] own_group(group_of@, lead@, j),
            forall|j: int|
                base_len <= j < i && name_at(names@, j) is None ==> #[trigger] group_of@[j] == SKIP,
            forall|j: int|
                base_len <= j < i && name_at(names@, j) is Some ==> #[trigger] joins_first(
                    names@,
                    group_of@,
                    lead@,
                    count as int,
                    j,
                ),
        decreases n - i,
    ))]
    while i < n {
        proof_decl! { let ghost old_group_of = group_of@; }
        proof_decl! { let ghost old_lead = lead@; }
        proof_decl! { let ghost old_count = count as int; }
        if i < base_len {
            // a base entry: a key of its own
            lead[count] = i;
            group_of[i] = count;
            count += 1;
        } else {
            match names[i] {
                None => group_of[i] = SKIP,
                Some(name) => {
                    let found = find_group(names, lead, count, name);
                    if found == SKIP {
                        // a name no group has: a new key
                        lead[count] = i;
                        group_of[i] = count;
                        count += 1;
                    } else {
                        group_of[i] = found;
                    }
                }
            }
        }
        proof! {
            // The entries before `i` keep their group, and the groups before
            // `old_count` their lead: what was said of them still holds.
            assert forall|j: int| 0 <= j < i implies #[trigger] group_of@[j] == old_group_of[j] by {}
            assert forall|g: int| 0 <= g < old_count implies #[trigger] lead@[g] == old_lead[g] by {}
            assert forall|j: int| 0 <= j < i + 1 && j < base_len implies #[trigger] own_group(
                group_of@,
                lead@,
                j,
            ) by {
                if j < i {
                    assert(own_group(old_group_of, old_lead, j));
                    assert(j < old_count);
                    assert(group_of@[j] == old_group_of[j]);
                    assert(lead@[j] == old_lead[j]);
                } else {
                    assert(i < base_len && old_count == i);
                    assert(group_of@[i as int] == i && lead@[i as int] == i);
                }
            }
            assert forall|j: int| 0 <= j < i + 1 implies #[trigger] placed(
                group_of@,
                lead@,
                count as int,
                j,
            ) by {
                if j < i {
                    assert(placed(old_group_of, old_lead, old_count, j));
                }
            }
            assert forall|j: int|
                base_len <= j < i + 1 && name_at(names@, j) is Some implies #[trigger] joins_first(
                names@,
                group_of@,
                lead@,
                count as int,
                j,
            ) by {
                if j < i {
                    assert(joins_first(names@, old_group_of, old_lead, old_count, j));
                    assert(none_before(names@, lead@, group_of@[j] as int, j));
                }
            }
        }
        i += 1;
    }
    count
}

/// Chains each group's entries, in one pass from the last entry: `next[j]`
/// is the next entry of `j`'s group ([`SKIP`] after its last one, and for an
/// entry left out). `last` is scratch, a place for each of the `count`
/// groups.
///
/// Proved (`next_ok`): each step goes to the next entry of the same group,
/// skipping none, so following `next` from the entry that opens a group
/// (`group_keys`' `lead`, the group's first entry) visits every entry of
/// that group in order, and nothing else: a key's values in one pass over
/// the entries, not one pass per key.
#[verus_spec(
    requires
        old(next)@.len() == group_of@.len(),
        count <= old(last)@.len(),
        forall|j: int| 0 <= j < group_of@.len() ==> group_of@[j] == SKIP || group_of@[j] < count,
    ensures
        final(next)@.len() == group_of@.len(),
        forall|j: int| 0 <= j < group_of@.len() ==> #[trigger] next_ok(group_of@, final(next)@, j),
)]
pub(crate) fn chain_groups(
    group_of: &[usize],
    count: usize,
    next: &mut [usize],
    last: &mut [usize],
) {
    let n = group_of.len();
    let mut g = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            g <= count,
            count <= last@.len(),
            next@.len() == n,
            forall|h: int| 0 <= h < g ==> last@[h] == SKIP,
        decreases count - g,
    ))]
    while g < count {
        last[g] = SKIP;
        g += 1;
    }
    let mut i = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n == group_of@.len(),
            next@.len() == n,
            count <= last@.len(),
            forall|j: int| 0 <= j < n ==> group_of@[j] == SKIP || group_of@[j] < count,
            forall|h: int| 0 <= h < count ==> #[trigger] first_from(group_of@, last@[h], h, i as int),
            forall|j: int| i <= j < n ==> #[trigger] next_ok(group_of@, next@, j),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let g = group_of[i];
        proof_decl! { let ghost old_next = next@; }
        proof_decl! { let ghost old_last = last@; }
        if g == SKIP {
            next[i] = SKIP;
            proof! {
                assert forall|h: int| 0 <= h < count implies #[trigger] first_from(
                    group_of@,
                    last@[h],
                    h,
                    i as int,
                ) by {
                    assert(first_from(group_of@, old_last[h], h, i + 1));
                }
            };
        } else {
            next[i] = last[g];
            last[g] = i;
            proof! {
                assert(first_from(group_of@, old_last[g as int], g as int, i + 1));
                assert(next_ok(group_of@, next@, i as int));
                assert forall|h: int| 0 <= h < count implies #[trigger] first_from(
                    group_of@,
                    last@[h],
                    h,
                    i as int,
                ) by {
                    if h != g {
                        assert(last@[h] == old_last[h]);
                        assert(first_from(group_of@, old_last[h], h, i + 1));
                    }
                }
            };
        }
        proof! {
            assert forall|j: int| i <= j < n implies #[trigger] next_ok(group_of@, next@, j) by {
                if j > i {
                    assert(next@[j] == old_next[j]);
                    assert(next_ok(group_of@, old_next, j));
                }
            }
        };
    }
}

/// Where the run of tables that ends `table` starts: the layers after the
/// last one that is not a table, or `None` when the last one is not.
/// `table[i]` says whether layer `i` is a table.
///
/// Proved: `None` exactly when the last layer is not a table; `Some(start)` is
/// a run: every layer from `start` is a table, and the one before it is not
/// (none, when it starts at the first layer). A layer that is not a table
/// replaces what the layers before it gave, so this is where a merge starts
/// again, and a table after it merges onto it.
#[verus_spec(r =>
    ensures
        (table@.len() > 0 && !table@[table@.len() - 1]) == (r is None),
        r matches Some(start) ==> {
            &&& start <= table@.len()
            &&& forall|i: int| start <= i < table@.len() ==> #[trigger] table@[i]
            &&& start == 0 || !table@[start - 1]
        },
)]
pub(crate) fn run_start(table: &[bool]) -> Option<usize> {
    let n = table.len();
    if n > 0 && !table[n - 1] {
        return None;
    }
    let mut start = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= n,
            n == table@.len(),
            forall|i: int| start <= i < n ==> #[trigger] table@[i],
        decreases start,
    ))]
    while start > 0 && table[start - 1] {
        start -= 1;
    }
    Some(start)
}

// The contract: what the code above is proved against. Ghost only, erased from a normal build.
verus! {

/// The name of entry `i`, as bytes: `None` for a key that is not a string.
pub(crate) open spec fn name_at(names: Seq<Option<&[u8]>>, i: int) -> Option<Seq<u8>> {
    match names[i] {
        Some(name) => Some(name@),
        None => None,
    }
}

/// No group before `g` has the name of entry `j`.
pub(crate) open spec fn none_before(
    names: Seq<Option<&[u8]>>,
    lead: Seq<usize>,
    g: int,
    j: int,
) -> bool {
    forall|h: int| 0 <= h < g ==> name_at(names, #[trigger] lead[h] as int) != name_at(names, j)
}

/// Entry `j` (after the base, with a name) joined the first of the `count`
/// groups whose name is its own.
pub(crate) open spec fn joins_first(
    names: Seq<Option<&[u8]>>,
    group_of: Seq<usize>,
    lead: Seq<usize>,
    count: int,
    j: int,
) -> bool {
    &&& group_of[j] != SKIP
    &&& group_of[j] < count
    &&& name_at(names, lead[group_of[j] as int] as int) == name_at(names, j)
    &&& none_before(names, lead, group_of[j] as int, j)
}

/// Entry `j` of the base is a group of its own: group `j`, opened by it.
pub(crate) open spec fn own_group(group_of: Seq<usize>, lead: Seq<usize>, j: int) -> bool {
    group_of[j] == j && lead[j] == j
}

/// Entry `j` is in a group opened by it or an entry before it, or left out.
pub(crate) open spec fn placed(group_of: Seq<usize>, lead: Seq<usize>, count: int, j: int) -> bool {
    group_of[j] == SKIP || (group_of[j] < count && lead[group_of[j] as int] <= j)
}

/// `next[j]` is the entry after `j` of `j`'s group: the first entry after
/// `j` in it, or [`SKIP`] when none is. Nothing is said of an entry left out.
pub(crate) open spec fn next_ok(group_of: Seq<usize>, next: Seq<usize>, j: int) -> bool {
    group_of[j] != SKIP ==> if next[j] == SKIP {
        forall|k: int| j < k < group_of.len() ==> group_of[k] != group_of[j]
    } else {
        &&& j < next[j] < group_of.len()
        &&& group_of[next[j] as int] == group_of[j]
        &&& forall|k: int| j < k < next[j] ==> group_of[k] != group_of[j]
    }
}

/// `at` is the first entry of group `h` from `i` on: [`SKIP`] when none is.
pub(crate) open spec fn first_from(group_of: Seq<usize>, at: usize, h: int, i: int) -> bool {
    if at == SKIP {
        forall|k: int| i <= k < group_of.len() ==> group_of[k] != h
    } else {
        &&& i <= at < group_of.len()
        &&& group_of[at as int] == h
        &&& forall|k: int| i <= k < at ==> group_of[k] != h
    }
}

} // verus!

/// An empty table.
#[must_use]
pub fn empty() -> NodeRef {
    let mut builder = Builder::new();
    builder.map().end();
    // One empty mapping, opened and ended: a build that cannot fail.
    builder
        .finish()
        .unwrap_or_else(|_| NodeRef::null_at(crate::node::Mark::default()))
}

/// Merges `layers` in order onto an empty table, in one pass: a key that
/// several layers hold is merged recursively, a key one layer holds is that
/// layer's subtree, shared. When a layer is not a table, it replaces what
/// the layers before it gave, and the tables after it merge onto it.
///
/// The result keeps the positions a merge in place would: a table that
/// merges others sits where the first of them does (the empty table at
/// [`crate::node::Mark::default`] at the top), a key keeps the node of the
/// first layer that holds it, and everything else is the layer's own node.
///
/// # Errors
///
/// The [`BuildError`] of a tree the builder cannot make: more nodes,
/// children or text than a tree's `u32` indexes hold
/// ([`BuildError::TooLarge`]). It was an empty table, silently (#2626).
pub fn merge_layers<'a>(layers: impl IntoIterator<Item = Node<'a>>) -> Result<NodeRef, BuildError> {
    let mut scratch = Scratch::default();
    scratch.values.extend(layers);
    let count = scratch.values.len();
    let mut builder = Builder::new();
    let Some(start) = run_of_tables(&mut scratch, 0) else {
        if let Some(last) = scratch.values.last() {
            builder.graft(*last);
        }
        return builder.finish();
    };
    match scratch.values.get(start).copied() {
        // A layer that is not a table came before the run: the run's first
        // table is the base, every key of it kept.
        Some(first) if start > 0 => {
            merge_tables(&mut builder, &mut scratch, first, start + 1, count);
        }
        // The empty table is the base.
        _ => {
            builder.at(crate::node::Mark::default()).map();
            merge_entries(&mut builder, &mut scratch, None, start, count);
            builder.at(crate::node::Mark::default()).end();
        }
    }
    builder.finish()
}

/// The bookkeeping of one merge, on the heap and shared by every level of
/// its recursion. A level appends what it needs at the end of each vector
/// (its entries, their names, groups and chains, a key's values, the
/// layers' table flags), works on that, and truncates back before it
/// returns, so a level keeps a few indexes on the stack whatever its tables
/// hold (#2626: arrays of 24 entries on the stack put ~1.6 KB a level into
/// a recursion as deep as the tables nest). A merge allocates these
/// vectors once, as they grow, not once a table.
#[derive(Default)]
struct Scratch<'n> {
    /// The layers a level merges: the values of one key, in layer order.
    values: Vec<Node<'n>>,
    /// Whether each of `values` is a table, for [`run_start`].
    tables: Vec<bool>,
    /// The entries a level merges: the base's, then the layers'.
    entries: Vec<Entry<'n>>,
    /// Each entry's key as bytes, `None` for one that is not a string.
    names: Vec<Option<&'n [u8]>>,
    /// Each entry's group ([`group_keys`]).
    group_of: Vec<usize>,
    /// The entry that opens each group ([`group_keys`]).
    lead: Vec<usize>,
    /// Each entry's next entry in its group ([`chain_groups`]).
    next: Vec<usize>,
    /// [`chain_groups`]' scratch.
    last: Vec<usize>,
}

/// Where the run of tables after the last value that is not one starts, in
/// `scratch.values` from `from` on: `None` when the last value is not a
/// table ([`run_start`], proved).
fn run_of_tables(scratch: &mut Scratch<'_>, from: usize) -> Option<usize> {
    let Scratch { values, tables, .. } = scratch;
    let mark = tables.len();
    tables.extend(
        values
            .get(from..)
            .unwrap_or_default()
            .iter()
            .map(|value| is_table(*value)),
    );
    let start = run_start(tables.get(mark..).unwrap_or_default());
    tables.truncate(mark);
    start.map(|start| from + start)
}

fn is_table(node: Node<'_>) -> bool {
    matches!(node.value(), Value::Map(_))
}

/// Merges the values one key holds in several layers, in order: those of
/// `scratch.values` from `from` on.
fn merge_values(builder: &mut Builder, scratch: &mut Scratch<'_>, from: usize) {
    let end = scratch.values.len();
    match run_of_tables(scratch, from) {
        Some(start) if start + 1 < end => {
            if let Some(first) = scratch.values.get(start).copied() {
                merge_tables(builder, scratch, first, start + 1, end);
            }
        }
        _ => {
            if let Some(last) = scratch.values.get(from..).and_then(<[_]>::last) {
                builder.graft(*last);
            }
        }
    }
}

/// `base`, a table, with the layers `scratch.values[from..to]` merged onto
/// it: at `base`'s positions.
fn merge_tables<'n>(
    builder: &mut Builder,
    scratch: &mut Scratch<'n>,
    base: Node<'n>,
    from: usize,
    to: usize,
) {
    builder.at(base.start()).map();
    merge_entries(builder, scratch, Some(base), from, to);
    builder.at(base.end()).end();
}

/// The entries of `base` (every one of them), then the string-keyed entries
/// of the layers `scratch.values[from..to]`, merged key by key: the keys in
/// order of first appearance, a replaced key at the place of its first
/// holder ([`group_keys`], proved), each key's values gathered by following
/// its chain ([`chain_groups`], proved), in one pass over the entries.
fn merge_entries<'n>(
    builder: &mut Builder,
    scratch: &mut Scratch<'n>,
    base: Option<Node<'n>>,
    from: usize,
    to: usize,
) {
    let mark = scratch.entries.len();
    if let Some(entries) = base.and_then(Node::entries) {
        scratch.entries.extend(entries);
    }
    let base_len = scratch.entries.len() - mark;
    for at in from..to {
        let layer = scratch.values.get(at).copied();
        if let Some(entries) = layer.and_then(Node::entries) {
            scratch.entries.extend(entries);
        }
    }
    let total = scratch.entries.len() - mark;
    let Scratch {
        entries,
        names,
        group_of,
        lead,
        next,
        last,
        ..
    } = &mut *scratch;
    let mine = entries.get(mark..).unwrap_or_default();
    names.extend(
        mine.iter()
            .map(|entry| entry.key.as_str().map(str::as_bytes)),
    );
    for column in [&mut *group_of, &mut *lead, &mut *next, &mut *last] {
        column.resize(mark + total, SKIP);
    }
    let groups = group_keys(
        names.get(mark..).unwrap_or_default(),
        base_len,
        group_of.get_mut(mark..).unwrap_or_default(),
        lead.get_mut(mark..).unwrap_or_default(),
    );
    chain_groups(
        group_of.get(mark..).unwrap_or_default(),
        groups,
        next.get_mut(mark..).unwrap_or_default(),
        last.get_mut(mark..).unwrap_or_default(),
    );
    for group in 0..groups {
        let Some(first) = scratch.lead.get(mark + group).copied() else {
            break;
        };
        // The key's values, in layer order: its chain from the entry that
        // opens it (`next` goes forward, so this ends).
        let values_from = scratch.values.len();
        let mut at = first;
        while let Some(entry) = scratch.entries.get(mark + at).copied() {
            scratch.values.push(entry.value);
            match scratch.next.get(mark + at).copied() {
                Some(after) if after != SKIP => at = after,
                _ => break,
            }
        }
        if let Some(entry) = scratch.entries.get(mark + first).copied() {
            builder.graft(entry.key);
            merge_values(builder, scratch, values_from);
        }
        scratch.values.truncate(values_from);
    }
    let Scratch {
        entries,
        names,
        group_of,
        lead,
        next,
        last,
        ..
    } = scratch;
    entries.truncate(mark);
    names.truncate(mark);
    for column in [group_of, lead, next, last] {
        column.truncate(mark);
    }
}

/// The groups of a keyed merge: [`group_keys`]' groups of `names` (the first
/// `base_len` each its own) and [`chain_groups`]' chains, the plan
/// `fold::lemma_plan_is_the_fold` proves is the documented pairwise merge.
pub(crate) struct Plan {
    /// How many groups (keys) there are.
    pub(crate) count: usize,
    /// The entry that opens each group, in first-appearance order.
    pub(crate) lead: Vec<usize>,
    /// Each entry's next entry in its group, [`SKIP`] after its last.
    pub(crate) next: Vec<usize>,
}

impl Plan {
    /// The plan of `names` (`None` for an entry left out after the base).
    pub(crate) fn new(names: &[Option<&[u8]>], base_len: usize) -> Self {
        let total = names.len();
        let (mut group_of, mut lead) = (vec![SKIP; total], vec![SKIP; total]);
        let (mut next, mut last) = (vec![SKIP; total], vec![SKIP; total]);
        let count = group_keys(names, base_len, &mut group_of, &mut lead);
        chain_groups(&group_of, count, &mut next, &mut last);
        lead.truncate(count);
        Plan { count, lead, next }
    }

    /// The entries of group `group`, in order: its chain from the entry that
    /// opens it (`fold::lemma_chain_is_the_values`).
    pub(crate) fn members(&self, group: usize) -> impl Iterator<Item = usize> + '_ {
        let first = self.lead.get(group).copied().unwrap_or(SKIP);
        std::iter::successors((first != SKIP).then_some(first), |&at| {
            self.next.get(at).copied().filter(|&after| after != SKIP)
        })
    }
}

/// The value of `key` in a table node, if it is one.
pub fn get<'n>(node: Node<'n>, key: &str) -> Option<Node<'n>> {
    node.get(key)
}

/// The tree as JSON: tables as objects, arrays as arrays, a date or time as
/// its TOML text, and a float that JSON cannot hold (`inf`, `-inf`, `nan`) as
/// that word.
///
/// The walk enters each node through [`Visits`], with the tree's
/// [`Node::expansion_bound`] as its budget (#2625): at least every node it
/// meets, so nothing a loader made is cut short; a tree past it is written up
/// to the budget, `null` where the walk stopped and its collections ended
/// there.
pub fn to_json(node: Node<'_>) -> Json {
    within(node, &mut Visits::for_node(node)).0
}

/// [`to_json`], entering at most `visits`' limit of nodes; `false` with the
/// JSON once the budget is spent, so the caller enters no further sibling.
fn within(node: Node<'_>, visits: &mut Visits) -> (Json, bool) {
    if !visits.enter() {
        return (Json::Null, false);
    }
    let json = match node.value() {
        Value::Null => Json::Null,
        Value::Bool(flag) => Json::Bool(flag),
        Value::Int(integer) => Json::from(integer),
        Value::Float(float) => serde_json::Number::from_f64(float).map_or_else(
            || {
                Json::String(
                    if float.is_nan() {
                        "nan"
                    } else if float > 0.0 {
                        "inf"
                    } else {
                        "-inf"
                    }
                    .to_owned(),
                )
            },
            Json::Number,
        ),
        Value::Str(text) | Value::Datetime(text) => Json::String(text.to_owned()),
        Value::Seq(items) => {
            let mut array = Vec::with_capacity(items.len());
            for item in items {
                let (json, whole) = within(item, visits);
                array.push(json);
                if !whole {
                    return (Json::Array(array), false);
                }
            }
            Json::Array(array)
        }
        Value::Map(entries) => {
            let mut map = Map::new();
            for entry in entries {
                // The key is written as its text, not walked: it is entered as one node.
                if !visits.enter() {
                    return (Json::Object(map), false);
                }
                let (json, whole) = within(entry.value, visits);
                map.insert(entry.key.to_string(), json);
                if !whole {
                    return (Json::Object(map), false);
                }
            }
            Json::Object(map)
        }
    };
    (json, true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::configuration::toml::parse;
    use crate::node::Mark;

    #[test]
    fn a_walk_past_its_budget_stops_at_the_budget() {
        let bomb = crate::node::load(
            "a: &a [x, x, x, x, x, x, x, x, x, x]\n\
             b: &b [*a, *a, *a, *a, *a, *a, *a, *a, *a, *a]\n\
             c: {k: [*b, *b, *b, *b, *b, *b, *b, *b, *b, *b]}\n",
        )
        .unwrap();
        let c = bomb.root_node().unwrap().get("c").unwrap();
        let mut visits = Visits::new(50);
        let (json, whole) = within(c, &mut visits);
        assert!(!whole);
        assert_eq!(visits.entered_count(), 50);
        // `c`, its key, the list, one `b` and five `a`s, then the 41 strings
        // they reach first, and `null` where the walk stopped.
        let text = json.to_string();
        assert_eq!(text.matches('x').count(), 50 - 9);
        assert!(text.ends_with("\"x\",null]]]}"), "{text}");
        // Within the tree's own bound, the whole tree is written.
        assert_eq!(to_json(c).to_string().matches('x').count(), 1000);
    }

    #[test]
    fn tables_merge_and_everything_else_replaces() {
        let base = parse("a = 1\nlist = [1, 2]\n[t]\nx = 1\ny = 2\n").unwrap();
        let over = parse("list = [3]\nb = 2\n[t]\ny = 3\nz = 4\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]).unwrap();
        assert_eq!(
            to_json(merged.node()),
            serde_json::json!({"a": 1, "list": [3], "b": 2, "t": {"x": 1, "y": 3, "z": 4}})
        );
        let Value::Map(entries) = merged.node().value() else {
            panic!("a table");
        };
        let keys: Vec<_> = entries.iter().map(|e| e.key.to_string()).collect();
        assert_eq!(keys, ["a", "list", "t", "b"]);
    }

    #[test]
    fn a_table_replaces_a_scalar_and_a_scalar_replaces_a_table() {
        let base = parse("a = 1\n[b]\nx = 1\n").unwrap();
        let over = parse("b = 2\n[a]\ny = 1\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]).unwrap();
        assert_eq!(
            to_json(merged.node()),
            serde_json::json!({"a": {"y": 1}, "b": 2})
        );
    }

    /// The positions are those of a merge in place: the top table at the
    /// default mark, a merged table where its first layer has it, a key of
    /// its first layer, and a replaced value at its own layer's place. A
    /// node is equal to its layer's, positions included (a graft copies it).
    #[test]
    fn the_merge_keeps_the_first_layers_positions() {
        let base = parse("a = 1\n[t]\nx = 1\n").unwrap();
        let over = parse("\n\na = 2\n[t]\ny = 2\n[u]\nz = 3\n").unwrap();
        let merged = merge_layers([base.node(), over.node()]).unwrap();
        let root = merged.node();
        assert_eq!(
            (root.start(), root.end()),
            (Mark::default(), Mark::default())
        );
        let (base, over) = (base.node(), over.node());
        fn entry<'n>(node: Node<'n>, key: &str) -> crate::tree::Entry<'n> {
            node.entry(key).unwrap()
        }
        assert_eq!(entry(root, "a").key, entry(base, "a").key);
        assert_eq!(entry(root, "a").value, entry(over, "a").value);
        let t = entry(root, "t").value;
        assert_eq!(
            (t.start(), t.end()),
            (base.get("t").unwrap().start(), base.get("t").unwrap().end())
        );
        assert!(!t.is_same(base.get("t").unwrap()));
        assert_eq!(entry(root, "u").value, entry(over, "u").value);
        assert_eq!(
            entry(t, "y").value,
            over.get("t").unwrap().get("y").unwrap()
        );
    }

    /// A layer that is not a table replaces the layers before it, and the
    /// tables after it merge onto it from its own first table.
    #[test]
    fn a_layer_that_is_not_a_table_starts_again() {
        let one = parse("a = 1\n").unwrap();
        let two = parse("b = 2\n").unwrap();
        let three = parse("c = 3\n").unwrap();
        let scalar = two.node().get("b").unwrap();
        let merged = merge_layers([one.node(), scalar]).unwrap();
        assert_eq!(merged.node(), scalar);
        let merged = merge_layers([one.node(), scalar, two.node(), three.node()]).unwrap();
        assert_eq!(to_json(merged.node()), serde_json::json!({"b": 2, "c": 3}));
        assert_eq!(merged.node().start(), two.node().start());
        assert_eq!(
            to_json(merge_layers([]).unwrap().node()),
            serde_json::json!({})
        );
        assert_eq!(to_json(empty().node()), serde_json::json!({}));
    }

    /// A table as the documented pairwise merge reads it, and a value that
    /// replaces what was there.
    #[derive(Clone, Debug, PartialEq)]
    enum Doc {
        Table(Vec<(String, Doc)>),
        Leaf(String),
    }

    fn doc_of(node: Node<'_>) -> Doc {
        match node.value() {
            Value::Map(entries) => Doc::Table(
                entries
                    .into_iter()
                    .map(|entry| (entry.key.to_string(), doc_of(entry.value)))
                    .collect(),
            ),
            _ => Doc::Leaf(to_json(node).to_string()),
        }
    }

    /// The documented semantics, pairwise: a table merges into a table key by
    /// key (new keys after the others, a replaced key keeps its place);
    /// anything else replaces what was there.
    fn merge(a: Doc, b: Doc) -> Doc {
        match (a, b) {
            (Doc::Table(mut x), Doc::Table(y)) => {
                for (key, value) in y {
                    match x.iter().position(|(seen, _)| *seen == key) {
                        Some(at) => {
                            let old = std::mem::replace(&mut x[at].1, Doc::Leaf(String::new()));
                            x[at].1 = merge(old, value);
                        }
                        None => x.push((key, value)),
                    }
                }
                Doc::Table(x)
            }
            (_, b) => b,
        }
    }

    /// The layers folded left from the empty table (`merge_all`).
    fn merge_all(layers: &[Doc]) -> Doc {
        layers.iter().cloned().fold(Doc::Table(Vec::new()), merge)
    }

    /// A small configuration: scalars, arrays and tables of them, in a random
    /// order from a few names, so that layers overlap.
    fn document(dice: &mut u64) -> String {
        let mut next = |below: u64| {
            *dice ^= *dice << 13;
            *dice ^= *dice >> 7;
            *dice ^= *dice << 17;
            *dice % below
        };
        let mut names = ["a", "b", "c", "d"];
        for i in (1..names.len()).rev() {
            names.swap(i, usize::try_from(next(i as u64 + 1)).unwrap());
        }
        let keep = usize::try_from(next(5)).unwrap();
        let value = |n: u64| match n % 3 {
            0 => format!("{n}"),
            1 => format!("[{n}, 1]"),
            _ => format!("\"s{n}\""),
        };
        let mut scalars = String::new();
        let mut tables = String::new();
        for name in &names[..keep] {
            if next(2) == 0 {
                scalars.push_str(&format!("{name} = {}\n", value(next(9))));
                continue;
            }
            tables.push_str(&format!("[{name}]\n"));
            let mut subs = String::new();
            for sub in ["x", "y", "z"]
                .iter()
                .take(usize::try_from(next(4)).unwrap())
            {
                if next(2) == 0 {
                    tables.push_str(&format!("{sub} = {}\n", value(next(9))));
                } else {
                    subs.push_str(&format!("[{name}.{sub}]\np = {}\nq = 1\n", value(next(9))));
                }
            }
            tables.push_str(&subs);
        }
        scalars + &tables
    }

    /// The one-pass merge is the documented pairwise merge folded left over
    /// the layers, key order included (#2626: `group_keys` and `run_start`,
    /// proved, are its decisions; this holds the whole against the spec).
    #[test]
    fn the_one_pass_merge_is_the_pairwise_merge_folded_left() {
        let mut dice = 0x2545_f491_4f6c_dd1d_u64;
        for round in 0..400 {
            let texts: Vec<String> = (0..=round % 4).map(|_| document(&mut dice)).collect();
            let parsed: Vec<_> = texts.iter().map(|text| parse(text).unwrap()).collect();
            let merged = merge_layers(parsed.iter().map(NodeRef::node)).unwrap();
            let layers: Vec<Doc> = parsed.iter().map(|tree| doc_of(tree.node())).collect();
            assert_eq!(doc_of(merged.node()), merge_all(&layers), "{texts:#?}");
        }
        // A layer that is not a table starts again, and the tables after it merge onto it.
        let one = parse("a = 1\n[t]\nx = 1\n").unwrap();
        let two = parse("[t]\ny = 2\n[u]\nz = 3\n").unwrap();
        let scalar = one.node().get("a").unwrap();
        let merged = merge_layers([one.node(), scalar, two.node()]).unwrap();
        assert_eq!(
            doc_of(merged.node()),
            merge_all(&[doc_of(one.node()), doc_of(scalar), doc_of(two.node())])
        );
    }

    /// Layers nested as deep as a document may be merge on a thread with a
    /// 1 MiB stack: what a level of the merge keeps on the stack is small,
    /// whatever its tables hold. TOML's own reader stops near 80 tables; the
    /// layers here come from the YAML loader, which stops at `MAX_DEPTH`
    /// (a table and its value are two of it), as `merge_layers` takes any
    /// tree.
    #[test]
    fn the_deepest_layers_merge_on_a_small_stack() {
        let deepest = |leaf: &str| {
            (1..=crate::node::MAX_DEPTH).rev().find_map(|depth| {
                let text = "{a: ".repeat(depth) + leaf + &"}".repeat(depth);
                Some((depth, crate::node::load(&text).ok()?.root_node()?.to_ref()))
            })
        };
        let (depth, one) = deepest("{x: 1}").unwrap();
        let (_, two) = deepest("{y: 2}").unwrap();
        // A mapping and its value are two levels of the loader's depth.
        assert!(depth + 2 >= crate::node::MAX_DEPTH / 2, "{depth}");
        let merged = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(1 << 20)
                .spawn_scoped(scope, || {
                    let merged = merge_layers([one.node(), two.node()]).unwrap();
                    let mut node = merged.node();
                    let mut levels = 0;
                    while let Some(inner) = node.get("a") {
                        node = inner;
                        levels += 1;
                    }
                    (levels, node.get("x").is_some(), node.get("y").is_some())
                })
                .unwrap()
                .join()
                .unwrap()
        });
        assert_eq!(merged, (depth, true, true));
    }

    /// `group_keys` on entries that repeat a name, have none, and open in the base.
    #[test]
    fn keys_are_grouped_in_first_appearance_order() {
        let names: [Option<&[u8]>; 7] = [
            Some(b"a"),
            Some(b"b"),
            Some(b"a"),
            None,
            Some(b"b"),
            Some(b"c"),
            Some(b"a"),
        ];
        // Two base entries (`a`, `b`), then entries of later layers.
        let grouped = |base_len: usize| {
            let (mut group_of, mut lead) = ([0; 7], [0; 7]);
            let count = group_keys(&names, base_len, &mut group_of, &mut lead);
            (group_of, lead[..count].to_vec())
        };
        let (group_of, lead) = grouped(2);
        assert_eq!(group_of, [0, 1, 0, SKIP, 1, 2, 0]);
        assert_eq!(lead, [0, 1, 5]);
        // Base entries are one key each, even when they repeat a name.
        let (group_of, lead) = grouped(3);
        assert_eq!(group_of, [0, 1, 2, SKIP, 1, 3, 0]);
        assert_eq!(lead, [0, 1, 2, 5]);
        assert_eq!(run_start(&[true, false, true, true]), Some(2));
        assert_eq!(run_start(&[true, true]), Some(0));
        assert_eq!(run_start(&[true, false]), None);
        assert_eq!(run_start(&[]), Some(0));
    }

    /// A build that fails is an error for the caller, not an empty table
    /// (#2626: the merge's `finish` swallowed it). No loaded tree makes one
    /// fail but a merge past a tree's `u32` indexes (`TooLarge`); the
    /// builder's own misuse stands in for it here.
    #[test]
    fn a_failed_build_is_an_error_not_an_empty_table() {
        let mut builder = Builder::new();
        builder.end();
        assert_eq!(builder.finish(), Err(BuildError::NothingOpen));
        assert!(merge_layers([]).is_ok());
        let error = crate::configuration::resolve::merge_error(BuildError::TooLarge);
        assert_eq!(error.code(), None);
        assert!(
            error.message().contains("could not be merged"),
            "{}",
            error.message()
        );
    }

    #[test]
    fn floats_json_cannot_hold_are_words() {
        let node = parse("a = inf\nb = -inf\nc = nan\nd = 1979-05-27T07:32:00Z\n").unwrap();
        assert_eq!(
            to_json(node.node()),
            serde_json::json!({"a": "inf", "b": "-inf", "c": "nan", "d": "1979-05-27T07:32:00Z"})
        );
    }

    #[test]
    fn get_reads_a_key_of_a_table() {
        // #1614
        let document = parse("a = 1\n[t]\nx = \"y\"\n").unwrap();
        let table = get(document.node(), "t").unwrap();
        assert_eq!(to_json(table), serde_json::json!({"x": "y"}));
        assert_eq!(get(table, "x").and_then(|node| node.as_str()), Some("y"));
        assert!(get(document.node(), "b").is_none());
        assert!(get(get(document.node(), "a").unwrap(), "a").is_none());
    }
}
