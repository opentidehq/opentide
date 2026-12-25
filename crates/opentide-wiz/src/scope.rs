//! Verus: proved in #5173
//!
//! The walk over a filter tree that gives the warnings of "Source of a path" (V9) and
//! "Filters that never match" (V10). A group's *context* is what holds together with it: its
//! keys, its key groups and its `and` lists, and all of those above it; never a sibling of an
//! `or` list. [`scope`] reports a group dead only when no event satisfies it beside what is
//! above it.
//!
//! Only a field that holds one value is read: a leaf of a kind with several, and every leaf
//! below a technology filter or the matched response policies, gives no condition.
#![expect(
    clippy::many_single_char_names,
    reason = "the tree's `i`, the group `g` and the catalogue `c`, as in `filter`"
)]
#![expect(
    clippy::byte_char_slices,
    clippy::collapsible_if,
    clippy::manual_range_contains,
    clippy::ptr_arg,
    clippy::too_many_lines,
    reason = "the proved form: Verus has no specification of what the lint asks for"
)]

use vstd::prelude::*;

use crate::filter::{Catalogue, Code, Finding, Item, Shape, Value, bytes_eq, find};
#[cfg(verus_keep_ghost)]
use crate::filter::{field, items_of, members_of};
use crate::names::{Holds, holds, op_named};
#[cfg(verus_keep_ghost)]
use crate::names::{holds_of, op_of};
use crate::never::{Cond, Op, never};
#[cfg(verus_keep_ghost)]
use crate::never::{
    Event, Reading, State, all_on, good, op_holds, possible, possible_event, val_at,
};
use crate::origin::{is_name_first, path_origin};
#[cfg(verus_keep_ghost)]
use crate::origin::{name_first, quote_stop, word_end};

/// An `or` list of the context: its node and the group of its items.
#[verus_verify]
#[derive(Clone, Copy)]
struct Alternatives {
    node: usize,
    group: usize,
}

/// Whether the key is `or`.
#[verus_spec(r => ensures r == (name@ == seq![111u8, 114u8]))]
fn is_or(name: &[u8]) -> bool {
    let k = [b'o', b'r'];
    proof! { assert(k@ =~= seq![111u8, 114u8]); }
    bytes_eq(name, &k)
}

/// The string of the first member named `path`.
#[verus_spec(r =>
    ensures
        r matches Some(p) ==> path_of(tree@, members@) == Some(p@),
        r is None ==> path_of(tree@, members@) is None,
)]
fn path_in<'a>(tree: &'a [Value], members: &[(Vec<u8>, usize)]) -> Option<&'a [u8]> {
    let mut k = 0;
    proof! { assert(members@.skip(0) =~= members@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= members@.len(),
            path_of(tree@, members@) == path_of(tree@, members@.skip(k as int)),
        decreases members@.len() - k,
    ))]
    while k < members.len() {
        proof! {
            assert(members@.skip(k as int)[0] == members@[k as int]);
            assert(members@.skip(k as int).skip(1) =~= members@.skip(k + 1));
        }
        if matches!(op_named(members[k].0.as_slice()), Op::Path) {
            let i = members[k].1;
            if i < tree.len() {
                if let Value::String(s) = &tree[i] {
                    return Some(s.as_slice());
                }
            }
            return None;
        }
        k += 1;
    }
    None
}

/// Whether the path is `$` and then `.name`, `[0]` or `['name']` with no escape, and so
/// plain (V7); a plain path with an escape is not read.
#[verus_spec(r => ensures r == plain(p@))]
fn is_plain(p: &[u8]) -> bool {
    if p.is_empty() || p[0] != b'$' {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            1 <= i <= p@.len(),
            plain(p@) == segments(p@, i as int),
        decreases p@.len() - i,
    ))]
    while i < p.len() {
        let Some(next) = segment_end(p, i) else {
            return false;
        };
        i = next;
    }
    true
}

/// Where the segment at `i` ends.
#[verus_spec(r =>
    requires i < p@.len(),
    ensures
        r matches Some(n) ==> segment(p@, i as int) == Some(n as int) && i < n <= p@.len(),
        r is None ==> segment(p@, i as int) is None,
)]
fn segment_end(p: &[u8], i: usize) -> Option<usize> {
    if p.len() - i < 2 {
        return None;
    }
    let second = p[i + 1];
    if p[i] == b'.' {
        if !is_name_first(second) {
            return None;
        }
        let mut j = i + 2;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i + 2 <= j <= p@.len(),
                word_end(p@, i + 2) == word_end(p@, j as int),
            decreases p@.len() - j,
        ))]
        while j < p.len() && (is_name_first(p[j]) || (b'0' <= p[j] && p[j] <= b'9')) {
            j += 1;
        }
        return Some(j);
    }
    if p[i] != b'[' {
        return None;
    }
    if b'0' <= second && second <= b'9' {
        let mut j = i + 2;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i + 2 <= j <= p@.len(),
                digits_end(p@, i + 2) == digits_end(p@, j as int),
            decreases p@.len() - j,
        ))]
        while j < p.len() && b'0' <= p[j] && p[j] <= b'9' {
            j += 1;
        }
        if j < p.len() && p[j] == b']' && (second != b'0' || j == i + 2) {
            return Some(j + 1);
        }
        return None;
    }
    if !(second == b'\'' || second == b'"') {
        return None;
    }
    let mut j = i + 2;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i + 2 <= j <= p@.len(),
            quote_stop(p@, i + 2, second) == quote_stop(p@, j as int, second),
        decreases p@.len() - j,
    ))]
    while j < p.len() && p[j] != second && p[j] != b'\\' && p[j] >= 0x20 {
        j += 1;
    }
    if j < p.len() && p[j] == second && j + 1 < p.len() && p[j + 1] == b']' {
        Some(j + 2)
    } else {
        None
    }
}

/// What a group and all that holds together with it give.
#[verus_verify]
struct Found<'a> {
    /// The conditions.
    conds: Vec<Cond<'a>>,
    /// The `or` lists.
    ors: Vec<Alternatives>,
    /// The raw record paths: the node of each, and its text.
    paths: Vec<(usize, &'a [u8])>,
}

/// The conditions of the leaf at `i`, one per operator.
#[verus_spec(r =>
    requires
        i < tree@.len(),
        tree@[i as int] matches Value::Object(m) && m == *members,
    ensures
        r.ors@ == found.ors@,
        forall|e: Event, q: Reading|
            #![trigger all_hold(tree@, r.conds@, e, q)]
            conds_hold(tree@, i as int, members@, e((group as int, name@, path@)), q)
                && all_hold(tree@, found.conds@, e, q) ==> all_hold(tree@, r.conds@, e, q),
        r.conds@.len() >= found.conds@.len(),
)]
fn add_conds<'a>(
    tree: &[Value],
    i: usize,
    members: &Vec<(Vec<u8>, usize)>,
    group: usize,
    name: &'a [u8],
    path: &'a [u8],
    found: Found<'a>,
) -> Found<'a> {
    let mut out = found;
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= members@.len(),
            out.ors@ == found.ors@,
            out.conds@.len() >= found.conds@.len(),
            forall|e: Event, q: Reading|
                #![trigger all_hold(tree@, out.conds@, e, q)]
                conds_hold(tree@, i as int, members@, e((group as int, name@, path@)), q)
                    && all_hold(tree@, found.conds@, e, q) ==> all_hold(tree@, out.conds@, e, q),
        decreases members@.len() - k,
    ))]
    while k < members.len() {
        let value = members[k].1;
        if i < value && value < tree.len() {
            let cond = Cond {
                group,
                name,
                path,
                op: op_named(members[k].0.as_slice()),
                value,
                leaf: i,
            };
            proof_decl! { let ghost before = out.conds@; }
            out.conds.push(cond);
            proof! {
                assert forall|e: Event, q: Reading|
                    conds_hold(tree@, i as int, members@, e((group as int, name@, path@)), q)
                        && all_hold(tree@, found.conds@, e, q) implies #[trigger] all_hold(
                    tree@,
                    out.conds@,
                    e,
                    q,
                ) by {
                    assert(all_hold(tree@, before, e, q));
                    assert(member_cond_holds(tree@, i as int, members@[k as int], e((group as int, name@, path@)), q));
                    lemma_push(tree@, before, cond, e, q);
                }
            }
        }
        k += 1;
    }
    out
}

/// Adds what the leaf at `i`, of the kind `h`, under the key `name` of group `group`, gives.
#[verus_spec(r =>
    ensures
        r.ors@ == found.ors@,
        forall|e: Event, q: Reading|
            #![trigger all_hold(tree@, r.conds@, e, q)]
            leaf_holds(tree@, *c, i as int, h as int, group as int, name@, e, q)
                && all_hold(tree@, found.conds@, e, q) ==> all_hold(tree@, r.conds@, e, q),
        r.conds@.len() >= found.conds@.len(),
    decreases tree@.len() - i,
)]
fn collect_leaf<'a>(
    tree: &'a [Value],
    c: &Catalogue,
    i: usize,
    h: usize,
    group: usize,
    name: &'a [u8],
    found: Found<'a>,
) -> Found<'a> {
    let mut out = found;
    if i >= tree.len() || h >= c.groups.len() {
        return out;
    }
    let Value::Object(members) = &tree[i] else {
        return out;
    };
    let empty: &[u8] = &[];
    proof! { assert(empty@ =~= Seq::<u8>::empty()); }
    match holds(c.groups[h].name.as_slice()) {
        Holds::Several => out,
        Holds::One => add_conds(tree, i, members, group, name, empty, out),
        Holds::Path => {
            let Some(path) = path_in(tree, members.as_slice()) else {
                return out;
            };
            out.paths.push((i, path));
            if is_plain(path) {
                add_conds(tree, i, members, group, name, path, out)
            } else {
                out
            }
        }
        Holds::Parts => {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i < tree@.len(),
                    h < c.groups@.len(),
                    k <= members@.len(),
                    out.ors@ == found.ors@,
                    out.conds@.len() >= found.conds@.len(),
                    forall|e: Event, q: Reading|
                        #![trigger all_hold(tree@, out.conds@, e, q)]
                        leaf_holds(tree@, *c, i as int, h as int, group as int, name@, e, q)
                            && all_hold(tree@, found.conds@, e, q) ==> all_hold(tree@, out.conds@, e, q),
                    tree@[i as int] == Value::Object(*members),
                    holds_of(c.groups@[h as int].name@) == Holds::Parts,
                decreases members@.len() - k,
            ))]
            while k < members.len() {
                let child = members[k].1;
                let part = members[k].0.as_slice();
                if i < child && child < tree.len() {
                    if let Some(Shape::One(Item::Object(kind))) =
                        find(c.groups[h].fields.as_slice(), part)
                    {
                        if kind < c.groups.len() && c.groups[kind].operators {
                            proof_decl! { let ghost before = out.conds@; }
                            out = collect_leaf(tree, c, child, kind, h, part, out);
                            proof! {
                                assert forall|e: Event, q: Reading|
                                    leaf_holds(tree@, *c, i as int, h as int, group as int, name@, e, q)
                                        && all_hold(tree@, found.conds@, e, q) implies #[trigger] all_hold(
                                    tree@,
                                    out.conds@,
                                    e,
                                    q,
                                ) by {
                                    assert(part_holds(tree@, *c, i as int, h as int, members@[k as int], e, q));
                                    assert(all_hold(tree@, before, e, q));
                                }
                            }
                        }
                    }
                }
                k += 1;
            }
            out
        }
    }
}

/// Adds what the group at `i` gives.
#[verus_spec(r =>
    ensures
        forall|e: Event, q: Reading|
            #![trigger all_hold(tree@, r.conds@, e, q)]
            #![trigger ors_hold(tree@, *c, r.ors@, e, q)]
            group_holds(tree@, *c, i as int, g as int, e, q) && all_hold(tree@, found.conds@, e, q)
                && ors_hold(tree@, *c, found.ors@, e, q)
                ==> all_hold(tree@, r.conds@, e, q) && ors_hold(tree@, *c, r.ors@, e, q),
        forall|lo: int| lo <= i && #[trigger] all_below(found.ors@, lo) ==> all_below(r.ors@, lo),
        all_below(found.ors@, i as int) ==> all_below(r.ors@, i as int),
        r.conds@.len() >= found.conds@.len(),
    decreases tree@.len() - i,
)]
fn collect<'a>(
    tree: &'a [Value],
    c: &Catalogue,
    i: usize,
    g: usize,
    found: Found<'a>,
) -> Found<'a> {
    let mut out = found;
    if i >= tree.len() || g >= c.groups.len() {
        return out;
    }
    let Value::Object(members) = &tree[i] else {
        return out;
    };
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i < tree@.len(),
            g < c.groups@.len(),
            tree@[i as int] == Value::Object(*members),
            k <= members@.len(),
            out.conds@.len() >= found.conds@.len(),
            forall|lo: int| lo <= i && #[trigger] all_below(found.ors@, lo) ==> all_below(out.ors@, lo),
            all_below(found.ors@, i as int) ==> all_below(out.ors@, i as int),
            forall|e: Event, q: Reading|
                #![trigger all_hold(tree@, out.conds@, e, q)]
                #![trigger ors_hold(tree@, *c, out.ors@, e, q)]
                group_holds(tree@, *c, i as int, g as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    ==> all_hold(tree@, out.conds@, e, q) && ors_hold(tree@, *c, out.ors@, e, q),
        decreases members@.len() - k,
    ))]
    while k < members.len() {
        let child = members[k].1;
        let name = members[k].0.as_slice();
        proof_decl! {
            let ghost before = out;
        }
        if i < child && child < tree.len() {
            match find(c.groups[g].fields.as_slice(), name) {
                Some(Shape::Groups(h)) => {
                    if is_or(name) {
                        let alternatives = Alternatives {
                            node: child,
                            group: h,
                        };
                        out.ors.push(alternatives);
                        proof! {
                            assert forall|lo: int| lo <= i && #[trigger] all_below(found.ors@, lo) implies all_below(
                                out.ors@,
                                lo,
                            ) by {
                                assert(all_below(before.ors@, lo));
                            }
                        }
                    } else {
                        out = collect_items(tree, c, child, h, out);
                    }
                }
                Some(Shape::One(Item::Object(h))) => {
                    if h < c.groups.len() && !c.groups[h].operators {
                        out = collect(tree, c, child, h, out);
                    } else {
                        out = collect_leaf(tree, c, child, h, g, name, out);
                    }
                }
                _ => {}
            }
        }
        proof! {
            if all_below(found.ors@, i as int) {
                assert(all_below(before.ors@, i as int));
                assert(all_below(out.ors@, i as int));
            }
            assert forall|e: Event, q: Reading| #[trigger] group_holds(tree@, *c, i as int, g as int, e, q)
                implies member_holds(tree@, *c, i as int, g as int, members@[k as int], e, q) by {
                lemma_member(tree@, *c, i as int, g as int, k as int, e, q);
            }
            assert forall|e: Event, q: Reading|
                group_holds(tree@, *c, i as int, g as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    implies #[trigger] all_hold(tree@, out.conds@, e, q) && ors_hold(tree@, *c, out.ors@, e, q) by {
                assert(group_holds(tree@, *c, i as int, g as int, e, q));
                assert(all_hold(tree@, before.conds@, e, q));
                assert(ors_hold(tree@, *c, before.ors@, e, q));
            }
            assert forall|e: Event, q: Reading|
                group_holds(tree@, *c, i as int, g as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    implies #[trigger] ors_hold(tree@, *c, out.ors@, e, q) by {
                assert(group_holds(tree@, *c, i as int, g as int, e, q));
                assert(all_hold(tree@, before.conds@, e, q));
                assert(ors_hold(tree@, *c, before.ors@, e, q));
            }
        }
        k += 1;
    }
    out
}

/// Adds what each group of the `and` list at `v` gives.
#[verus_spec(r =>
    ensures
        forall|e: Event, q: Reading|
            #![trigger all_hold(tree@, r.conds@, e, q)]
            #![trigger ors_hold(tree@, *c, r.ors@, e, q)]
            items_hold(tree@, *c, v as int, h as int, e, q) && all_hold(tree@, found.conds@, e, q)
                && ors_hold(tree@, *c, found.ors@, e, q)
                ==> all_hold(tree@, r.conds@, e, q) && ors_hold(tree@, *c, r.ors@, e, q),
        forall|lo: int| lo <= v && #[trigger] all_below(found.ors@, lo) ==> all_below(r.ors@, lo),
        r.conds@.len() >= found.conds@.len(),
    decreases tree@.len() - v,
)]
fn collect_items<'a>(
    tree: &'a [Value],
    c: &Catalogue,
    v: usize,
    h: usize,
    found: Found<'a>,
) -> Found<'a> {
    let mut out = found;
    if v >= tree.len() {
        return out;
    }
    let Value::List(items) = &tree[v] else {
        return out;
    };
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            v < tree@.len(),
            tree@[v as int] == Value::List(*items),
            k <= items@.len(),
            out.conds@.len() >= found.conds@.len(),
            forall|lo: int| lo <= v && #[trigger] all_below(found.ors@, lo) ==> all_below(out.ors@, lo),
            forall|e: Event, q: Reading|
                #![trigger all_hold(tree@, out.conds@, e, q)]
                #![trigger ors_hold(tree@, *c, out.ors@, e, q)]
                items_hold(tree@, *c, v as int, h as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    ==> all_hold(tree@, out.conds@, e, q) && ors_hold(tree@, *c, out.ors@, e, q),
        decreases items@.len() - k,
    ))]
    while k < items.len() {
        let item = items[k];
        proof_decl! { let ghost before = out; }
        if v < item && item < tree.len() {
            out = collect(tree, c, item, h, out);
        }
        proof! {
            assert forall|e: Event, q: Reading| #[trigger] items_hold(tree@, *c, v as int, h as int, e, q)
                && v < items@[k as int] < tree@.len()
                implies group_holds(tree@, *c, items@[k as int] as int, h as int, e, q) by {
                lemma_item_of(tree@, *c, v as int, h as int, k as int, e, q);
            }
            assert forall|e: Event, q: Reading|
                items_hold(tree@, *c, v as int, h as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    implies #[trigger] all_hold(tree@, out.conds@, e, q) && ors_hold(tree@, *c, out.ors@, e, q) by {
                assert(items_hold(tree@, *c, v as int, h as int, e, q));
                assert(all_hold(tree@, before.conds@, e, q));
                assert(ors_hold(tree@, *c, before.ors@, e, q));
            }
            assert forall|e: Event, q: Reading|
                items_hold(tree@, *c, v as int, h as int, e, q) && all_hold(tree@, found.conds@, e, q)
                    && ors_hold(tree@, *c, found.ors@, e, q)
                    implies #[trigger] ors_hold(tree@, *c, out.ors@, e, q) by {
                assert(items_hold(tree@, *c, v as int, h as int, e, q));
                assert(all_hold(tree@, before.conds@, e, q));
                assert(ors_hold(tree@, *c, before.ors@, e, q));
            }
        }
        k += 1;
    }
    out
}

/// Whether the two are conditions on one field.
#[verus_spec(r => ensures r == one_field(*a, *b))]
fn same_field(a: &Cond<'_>, b: &Cond<'_>) -> bool {
    a.group == b.group && bytes_eq(a.name, b.name) && bytes_eq(a.path, b.path)
}

/// Which conditions of a field [`on_field`] takes.
#[verus_verify]
#[derive(Clone, Copy)]
enum Take {
    /// All of them.
    All,
    /// Those of one leaf.
    Leaf(usize),
}

/// The conditions on the field of `like` among the first `end` of `conds`.
#[verus_spec(r =>
    requires end <= conds@.len(),
    ensures
        forall|k: int| 0 <= k < r@.len() ==> one_field(*like, #[trigger] r@[k]),
        forall|e: Event, q: Reading|
            #![trigger all_hold(tree@, conds@, e, q)]
            all_hold(tree@, conds@, e, q) ==> all_hold(tree@, r@, e, q),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(unused_variables, reason = "only the contract reads the tree")
)]
fn on_field<'a>(
    tree: &[Value],
    conds: &[Cond<'a>],
    end: usize,
    like: &Cond<'a>,
    take: Take,
) -> Vec<Cond<'a>> {
    let mut out: Vec<Cond<'a>> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= end <= conds@.len(),
            forall|j: int| 0 <= j < out@.len() ==> one_field(*like, #[trigger] out@[j]),
            forall|e: Event, q: Reading|
                #![trigger all_hold(tree@, conds@, e, q)]
                all_hold(tree@, conds@, e, q) ==> all_hold(tree@, out@, e, q),
        decreases end - k,
    ))]
    while k < end {
        let cond = conds[k];
        let taken = match take {
            Take::All => true,
            Take::Leaf(leaf) => cond.leaf == leaf,
        };
        if taken && same_field(like, &cond) {
            proof_decl! { let ghost before = out@; }
            out.push(cond);
            proof! {
                assert forall|e: Event, q: Reading| #[trigger] all_hold(tree@, conds@, e, q) implies all_hold(
                    tree@,
                    out@,
                    e,
                    q,
                ) by {
                    assert(cond_holds(tree@, conds@[k as int], e, q));
                    lemma_push(tree@, before, cond, e, q);
                }
            }
        }
        k += 1;
    }
    out
}

/// Whether no event meets the conditions on the field of `like` among the first `end`.
#[verus_spec(r =>
    requires end <= conds@.len(),
    ensures r ==> forall|e: Event, q: Reading|
        good(q) && possible_event(e) ==> !#[trigger] all_hold(tree@, conds@, e, q),
)]
fn field_never(
    tree: &[Value],
    conds: &[Cond<'_>],
    end: usize,
    like: &Cond<'_>,
    take: Take,
) -> bool {
    let of_field = on_field(tree, conds, end, like, take);
    let dead = never(tree, of_field.as_slice());
    proof! {
        if dead {
            assert forall|e: Event, q: Reading| good(q) && possible_event(e) implies !#[trigger] all_hold(
                tree@,
                conds@,
                e,
                q,
            ) by {
                if all_hold(tree@, conds@, e, q) {
                    let st = e((like.group as int, like.name@, like.path@));
                    assert(all_hold(tree@, of_field@, e, q));
                    assert(possible(st));
                    assert forall|k: int| 0 <= k < of_field@.len() implies op_holds(
                        tree@,
                        (#[trigger] of_field@[k]).op,
                        of_field@[k].value,
                        st,
                        q,
                    ) by {
                        assert(one_field(*like, of_field@[k]));
                        assert(cond_holds(tree@, of_field@[k], e, q));
                    }
                    assert(all_on(tree@, of_field@, st, q));
                }
            }
        }
    }
    dead
}

/// The warnings of the group at `i`, `above` holding together with it, and whether no
/// event satisfies it beside `above`.
#[verus_spec(r =>
    ensures
        r.0 ==> forall|e: Event, q: Reading|
            good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
                ==> !#[trigger] group_holds(tree@, *c, i as int, g as int, e, q),
    decreases tree@.len() - i,
)]
fn scope<'a>(
    tree: &'a [Value],
    c: &Catalogue,
    i: usize,
    g: usize,
    above: &[Cond<'a>],
) -> (bool, Vec<Finding>) {
    let mut out: Vec<Finding> = Vec::new();
    let mut context: Vec<Cond<'a>> = Vec::new();
    let mut k = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            k <= above@.len(),
            context@ == above@.take(k as int),
        decreases above@.len() - k,
    ))]
    while k < above.len() {
        context.push(above[k]);
        proof! { assert(context@ =~= above@.take(k + 1)); }
        k += 1;
    }
    proof! { assert(context@ =~= above@); }
    let start = context.len();
    let ors: Vec<Alternatives> = Vec::new();
    proof_decl! { let ghost ors0 = ors@; }
    let found = collect(
        tree,
        c,
        i,
        g,
        Found {
            conds: context,
            ors,
            paths: Vec::new(),
        },
    );
    let conds = found.conds.as_slice();
    proof_decl! {
        let ghost held = |e: Event, q: Reading| good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
            && group_holds(tree@, *c, i as int, g as int, e, q);
    }
    proof! {
        assert(all_below(ors0, i as int));
        assert(all_below(found.ors@, i as int));
        assert forall|e: Event, q: Reading| #[trigger] held(e, q) implies all_hold(tree@, conds@, e, q)
            && ors_hold(tree@, *c, found.ors@, e, q) by {
            assert(ors_hold(tree@, *c, Seq::<Alternatives>::empty(), e, q));
        }
    }

    let mut p = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= found.paths@.len(),
        decreases found.paths@.len() - p,
    ))]
    while p < found.paths.len() {
        let (node, path) = found.paths[p];
        if path_origin(tree, c, conds, path) {
            out.push(Finding {
                code: Code::PathOrigin,
                node: path_node(tree, node),
            });
        }
        p += 1;
    }

    let mut dead = false;
    let mut j = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= j,
            conds@ == found.conds@,
            start <= conds@.len(),
            j <= conds@.len(),
            forall|e: Event, q: Reading| #[trigger] held(e, q) ==> all_hold(tree@, conds@, e, q),
            held == (|e: Event, q: Reading| good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
                && group_holds(tree@, *c, i as int, g as int, e, q)),
            dead ==> forall|e: Event, q: Reading| !#[trigger] held(e, q),
        decreases conds@.len() - j,
    ))]
    while j < conds.len() {
        let cond = conds[j];
        // A leaf's conditions follow each other.
        if j == start || conds[j - 1].leaf != cond.leaf {
            if field_never(tree, conds, conds.len(), &cond, Take::Leaf(cond.leaf)) {
                proof! { assert forall|e: Event, q: Reading| !#[trigger] held(e, q) by {
                    if held(e, q) { assert(all_hold(tree@, conds@, e, q)); }
                } }
                dead = true;
                out.push(Finding {
                    code: Code::NeverMatches,
                    node: cond.leaf,
                });
            }
        }
        j += 1;
    }

    let mut j = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= j,
            conds@ == found.conds@,
            start <= conds@.len(),
            j <= conds@.len(),
            forall|e: Event, q: Reading| #[trigger] held(e, q) ==> all_hold(tree@, conds@, e, q),
            held == (|e: Event, q: Reading| good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
                && group_holds(tree@, *c, i as int, g as int, e, q)),
            dead ==> forall|e: Event, q: Reading| !#[trigger] held(e, q),
        decreases conds@.len() - j,
    ))]
    while j < conds.len() {
        let cond = conds[j];
        if first_of_field(conds, start, j)
            && field_never(tree, conds, conds.len(), &cond, Take::All)
        {
            proof! { assert forall|e: Event, q: Reading| !#[trigger] held(e, q) by {
                if held(e, q) { assert(all_hold(tree@, conds@, e, q)); }
            } }
            dead = true;
            // Said once: not again where a leaf or a group above already said it.
            if !field_never(tree, conds, start, &cond, Take::All)
                && !some_leaf_never(tree, conds, start, &cond)
            {
                out.push(Finding {
                    code: Code::NeverMatches,
                    node: i,
                });
            }
        }
        j += 1;
    }

    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= found.ors@.len(),
            conds@ == found.conds@,
            all_below(found.ors@, i as int),
            forall|e: Event, q: Reading| #[trigger] held(e, q) ==> all_hold(tree@, conds@, e, q)
                && ors_hold(tree@, *c, found.ors@, e, q),
            held == (|e: Event, q: Reading| good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
                && group_holds(tree@, *c, i as int, g as int, e, q)),
            dead ==> forall|e: Event, q: Reading| !#[trigger] held(e, q),
        decreases found.ors@.len() - n,
    ))]
    while n < found.ors.len() {
        let or = found.ors[n];
        proof! { assert(found.ors@[n as int].node > i); }
        if i < or.node && or.node < tree.len() {
            if let Value::List(items) = &tree[or.node] {
                let mut all = !items.is_empty();
                let mut m = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        i < or.node < tree@.len(),
                        tree@[or.node as int] == Value::List(*items),
                        m <= items@.len(),
                        all ==> items@.len() > 0,
                        all ==> forall|a: int| 0 <= a < m ==> or.node < #[trigger] items@[a] < tree@.len()
                            && gone(tree@, *c, items@[a] as int, or.group as int, conds@),
                    decreases items@.len() - m,
                ))]
                while m < items.len() {
                    let item = items[m];
                    if or.node < item && item < tree.len() {
                        let (item_dead, mut found_below) = scope(tree, c, item, or.group, conds);
                        out.append(&mut found_below);
                        if !item_dead {
                            all = false;
                        }
                    } else {
                        all = false;
                    }
                    m += 1;
                }
                if all {
                    proof! { assert forall|e: Event, q: Reading| !#[trigger] held(e, q) by {
                        if held(e, q) {
                            assert(all_hold(tree@, conds@, e, q));
                            assert(ors_hold(tree@, *c, found.ors@, e, q));
                            assert(or_holds(tree@, *c, found.ors@[n as int].node as int, found.ors@[n as int].group as int, e, q));
                            lemma_some_item(tree@, *c, or.node as int, or.group as int, e, q);
                            let a = choose|a: int| 0 <= a < items@.len() && (or.node < items@[a] < tree@.len()
                                ==> group_holds(tree@, *c, #[trigger] items@[a] as int, or.group as int, e, q));
                            assert(gone(tree@, *c, items@[a] as int, or.group as int, conds@));
                        }
                    } }
                    dead = true;
                    out.push(Finding {
                        code: Code::NeverMatches,
                        node: or.node,
                    });
                }
            }
        }
        n += 1;
    }
    proof! { assert forall|e: Event, q: Reading|
        dead && good(q) && possible_event(e) && all_hold(tree@, above@, e, q)
            implies !#[trigger] group_holds(tree@, *c, i as int, g as int, e, q) by {
        if group_holds(tree@, *c, i as int, g as int, e, q) { assert(held(e, q)); }
    } }
    (dead, out)
}

/// Whether `conds[j]` is the first condition from `start` on its field.
#[verus_spec(r => requires j < conds@.len())]
fn first_of_field(conds: &[Cond<'_>], start: usize, j: usize) -> bool {
    let mut k = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant j < conds@.len(),
        decreases j - k,
    ))]
    while k < j {
        if same_field(&conds[k], &conds[j]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Whether a leaf from `start` on the field of `like` never matches by itself.
#[verus_spec(r => requires start <= conds@.len())]
fn some_leaf_never(tree: &[Value], conds: &[Cond<'_>], start: usize, like: &Cond<'_>) -> bool {
    let mut k = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= k,
        decreases conds@.len() - k,
    ))]
    while k < conds.len() {
        if same_field(like, &conds[k])
            && field_never(
                tree,
                conds,
                conds.len(),
                &conds[k],
                Take::Leaf(conds[k].leaf),
            )
        {
            return true;
        }
        k += 1;
    }
    false
}

/// The node of the `path` of the leaf at `i`.
#[verus_verify]
fn path_node(tree: &[Value], i: usize) -> usize {
    if i < tree.len() {
        if let Value::Object(members) = &tree[i] {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant k <= members@.len(),
                decreases members@.len() - k,
            ))]
            while k < members.len() {
                if matches!(op_named(members[k].0.as_slice()), Op::Path) {
                    return members[k].1;
                }
                k += 1;
            }
        }
    }
    i
}

/// The warnings of a filter tree that [`crate::filter::check`] found no error in (V9, V10).
#[must_use]
#[verus_verify]
pub fn warnings(tree: &[Value], c: &Catalogue) -> Vec<Finding> {
    let top: &[Cond<'_>] = &[];
    scope(tree, c, 0, 0, top).1
}

verus! {

/// The path: the string of the first member named `path`.
spec fn path_of(tree: Seq<Value>, members: Seq<(Vec<u8>, usize)>) -> Option<Seq<u8>>
    decreases members.len(),
{
    if members.len() == 0 {
        None
    } else if op_of(members[0].0@) == Op::Path {
        match val_at(tree, members[0].1) {
            Value::String(s) => Some(s@),
            _ => None,
        }
    } else {
        path_of(tree, members.skip(1))
    }
}

/// Where the digits from `i` end.
spec fn digits_end(p: Seq<u8>, i: int) -> int
    decreases p.len() - i,
{
    if 0 <= i < p.len() && 48 <= p[i] <= 57 {
        digits_end(p, i + 1)
    } else {
        i
    }
}

/// The segment at `i`: `.name`, `[index]` with no leading zero, or a quoted name with no
/// escape.
spec fn segment(p: Seq<u8>, i: int) -> Option<int> {
    if !(0 <= i && i + 1 < p.len()) {
        None
    } else if p[i] == 46u8 {
        if name_first(p[i + 1]) {
            Some(word_end(p, i + 2))
        } else {
            None
        }
    } else if p[i] != 91u8 {
        None
    } else if 48 <= p[i + 1] <= 57 {
        let j = digits_end(p, i + 2);
        if j < p.len() && p[j] == 93u8 && (p[i + 1] != 48u8 || j == i + 2) {
            Some(j + 1)
        } else {
            None
        }
    } else if p[i + 1] == 39u8 || p[i + 1] == 34u8 {
        let j = quote_stop(p, i + 2, p[i + 1]);
        if j < p.len() && p[j] == p[i + 1] && j + 1 < p.len() && p[j + 1] == 93u8 {
            Some(j + 2)
        } else {
            None
        }
    } else {
        None
    }
}

/// Segments from `i` to the end.
spec fn segments(p: Seq<u8>, i: int) -> bool
    decreases p.len() - i,
{
    i >= p.len() || match segment(p, i) {
        Some(n) => i < n <= p.len() && segments(p, n),
        None => false,
    }
}

/// `$` and segments.
spec fn plain(p: Seq<u8>) -> bool {
    p.len() > 0 && p[0] == 36u8 && segments(p, 1)
}

// ---- What an event satisfies ----
/// One condition holds of its field.
spec fn cond_holds(tree: Seq<Value>, c: Cond<'_>, e: Event, q: Reading) -> bool {
    op_holds(tree, c.op, c.value, e((c.group as int, c.name@, c.path@)), q)
}

spec fn all_hold(tree: Seq<Value>, conds: Seq<Cond<'_>>, e: Event, q: Reading) -> bool {
    forall|k: int| 0 <= k < conds.len() ==> cond_holds(tree, #[trigger] conds[k], e, q)
}

spec fn one_field(a: Cond<'_>, b: Cond<'_>) -> bool {
    a.group == b.group && a.name@ == b.name@ && a.path@ == b.path@
}

/// A member of the leaf at `i` holds, when its value is a later node.
spec fn member_cond_holds(
    tree: Seq<Value>,
    i: int,
    m: (Vec<u8>, usize),
    st: State,
    q: Reading,
) -> bool {
    i < m.1 < tree.len() ==> op_holds(tree, op_of(m.0@), m.1, st, q)
}

spec fn conds_hold(
    tree: Seq<Value>,
    i: int,
    members: Seq<(Vec<u8>, usize)>,
    st: State,
    q: Reading,
) -> bool {
    forall|k: int|
        0 <= k < members.len() ==> member_cond_holds(tree, i, #[trigger] members[k], st, q)
}

/// The event passes the leaf at `i` of the kind `h`, under the key `name` of `group`.
spec fn leaf_holds(
    tree: Seq<Value>,
    c: Catalogue,
    i: int,
    h: int,
    group: int,
    name: Seq<u8>,
    e: Event,
    q: Reading,
) -> bool
    decreases tree.len() - i, 1int,
{
    (0 <= i < tree.len() && 0 <= h < c.groups@.len()) ==> {
        let members = members_of(tree[i]);
        tree[i] is Object ==> match holds_of(c.groups@[h].name@) {
            Holds::Several => true,
            Holds::One => conds_hold(tree, i, members, e((group, name, Seq::empty())), q),
            Holds::Path => path_of(tree, members) matches Some(p) ==> plain(p) ==> conds_hold(
                tree,
                i,
                members,
                e((group, name, p)),
                q,
            ),
            Holds::Parts => forall|k: int|
                0 <= k < members.len() ==> part_holds(tree, c, i, h, #[trigger] members[k], e, q),
        }
    }
}

spec fn part_holds(
    tree: Seq<Value>,
    c: Catalogue,
    i: int,
    h: int,
    m: (Vec<u8>, usize),
    e: Event,
    q: Reading,
) -> bool
    decreases tree.len() - i, 0int,
{
    (0 <= i < m.1 < tree.len() && 0 <= h < c.groups@.len()) ==> match field(
        c.groups@[h].fields@,
        m.0@,
    ) {
        Some(Shape::One(Item::Object(kind))) => (kind < c.groups@.len()
            && c.groups@[kind as int].operators) ==> leaf_holds(
            tree,
            c,
            m.1 as int,
            kind as int,
            h,
            m.0@,
            e,
            q,
        ),
        _ => true,
    }
}

/// The event passes the group `g` at `i`: every key of it. What no condition reads, it
/// passes, so that a group no event passes here is one no event passes.
spec fn group_holds(tree: Seq<Value>, c: Catalogue, i: int, g: int, e: Event, q: Reading) -> bool
    decreases tree.len() - i, 1int,
{
    (0 <= i < tree.len() && 0 <= g < c.groups@.len() && tree[i] is Object) ==> {
        let members = members_of(tree[i]);
        forall|k: int|
            0 <= k < members.len() ==> member_holds(tree, c, i, g, #[trigger] members[k], e, q)
    }
}

spec fn member_holds(
    tree: Seq<Value>,
    c: Catalogue,
    i: int,
    g: int,
    m: (Vec<u8>, usize),
    e: Event,
    q: Reading,
) -> bool
    decreases tree.len() - i, 0int,
{
    (0 <= i < m.1 < tree.len() && 0 <= g < c.groups@.len()) ==> match field(
        c.groups@[g].fields@,
        m.0@,
    ) {
        Some(Shape::Groups(h)) => if m.0@ == seq![111u8, 114u8] {
            or_holds(tree, c, m.1 as int, h as int, e, q)
        } else {
            items_hold(tree, c, m.1 as int, h as int, e, q)
        },
        Some(Shape::One(Item::Object(h))) => if h < c.groups@.len()
            && !c.groups@[h as int].operators {
            group_holds(tree, c, m.1 as int, h as int, e, q)
        } else {
            leaf_holds(tree, c, m.1 as int, h as int, g, m.0@, e, q)
        },
        _ => true,
    }
}

/// Every group of the `and` list at `v`.
spec fn items_hold(tree: Seq<Value>, c: Catalogue, v: int, h: int, e: Event, q: Reading) -> bool
    decreases tree.len() - v, 2int,
{
    (0 <= v < tree.len() && tree[v] is List) ==> {
        let items = items_of(tree[v]);
        forall|k: int|
            0 <= k < items.len() ==> (v < items[k] < tree.len() ==> group_holds(
                tree,
                c,
                #[trigger] items[k] as int,
                h,
                e,
                q,
            ))
    }
}

/// Some group of the `or` list at `v`.
spec fn or_holds(tree: Seq<Value>, c: Catalogue, v: int, h: int, e: Event, q: Reading) -> bool
    decreases tree.len() - v, 2int,
{
    (0 <= v < tree.len() && tree[v] is List) ==> {
        let items = items_of(tree[v]);
        exists|k: int|
            0 <= k < items.len() && (v < items[k] < tree.len() ==> group_holds(
                tree,
                c,
                #[trigger] items[k] as int,
                h,
                e,
                q,
            ))
    }
}

spec fn ors_hold(
    tree: Seq<Value>,
    c: Catalogue,
    ors: Seq<Alternatives>,
    e: Event,
    q: Reading,
) -> bool {
    forall|k: int|
        0 <= k < ors.len() ==> or_holds(
            tree,
            c,
            (#[trigger] ors[k]).node as int,
            ors[k].group as int,
            e,
            q,
        )
}

/// No event passes the group beside `conds`.
spec fn gone(tree: Seq<Value>, c: Catalogue, i: int, g: int, conds: Seq<Cond<'_>>) -> bool {
    forall|e: Event, q: Reading|
        good(q) && possible_event(e) && all_hold(tree, conds, e, q) ==> !#[trigger] group_holds(
            tree,
            c,
            i,
            g,
            e,
            q,
        )
}

proof fn lemma_member(tree: Seq<Value>, c: Catalogue, i: int, g: int, k: int, e: Event, q: Reading)
    requires
        0 <= i < tree.len(),
        0 <= g < c.groups@.len(),
        tree[i] is Object,
        0 <= k < members_of(tree[i]).len(),
        group_holds(tree, c, i, g, e, q),
    ensures
        member_holds(tree, c, i, g, members_of(tree[i])[k], e, q),
{
}

proof fn lemma_item_of(tree: Seq<Value>, c: Catalogue, v: int, h: int, k: int, e: Event, q: Reading)
    requires
        0 <= v < tree.len(),
        tree[v] is List,
        0 <= k < items_of(tree[v]).len(),
        v < items_of(tree[v])[k] < tree.len(),
        items_hold(tree, c, v, h, e, q),
    ensures
        group_holds(tree, c, items_of(tree[v])[k] as int, h, e, q),
{
}

proof fn lemma_some_item(tree: Seq<Value>, c: Catalogue, v: int, h: int, e: Event, q: Reading)
    requires
        0 <= v < tree.len(),
        tree[v] is List,
        or_holds(tree, c, v, h, e, q),
    ensures
        exists|k: int|
            0 <= k < items_of(tree[v]).len() && (v < items_of(tree[v])[k] < tree.len()
                ==> group_holds(tree, c, #[trigger] items_of(tree[v])[k] as int, h, e, q)),
{
}

/// Every `or` list is below `lo`.
spec fn all_below(ors: Seq<Alternatives>, lo: int) -> bool {
    forall|k: int| 0 <= k < ors.len() ==> (#[trigger] ors[k]).node > lo
}

proof fn lemma_push(tree: Seq<Value>, conds: Seq<Cond<'_>>, cond: Cond<'_>, e: Event, q: Reading)
    requires
        all_hold(tree, conds, e, q),
        cond_holds(tree, cond, e, q),
    ensures
        all_hold(tree, conds.push(cond), e, q),
{
    assert forall|k: int| 0 <= k < conds.push(cond).len() implies cond_holds(
        tree,
        #[trigger] conds.push(cond)[k],
        e,
        q,
    ) by {
        if k < conds.len() {
            assert(conds.push(cond)[k] == conds[k]);
        }
    }
}

} // verus!
