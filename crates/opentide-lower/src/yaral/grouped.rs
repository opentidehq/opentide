//! What the `group` of `match` and `outcome` gives: one row for each group that the pages
//! make of the same rows (`meaning::stages::groups::grouped`), with what the functions of
//! `outcome` give of it.
//!
//! The rows below the `group` are taken to fit the rows of the meaning, one by one and in one
//! order ([`rows_fit`]): that the inputs and the joins give those is proved elsewhere. Each is
//! of one window, or of none where `match` has none: a row that is in several hops is there
//! once for each. A window before or after an event is not this: the module groups by that
//! event too, the pages by the window alone. `window.first` and `window.last` read their rows in
//! an order, which changes nothing of the others (`told::groups::ended`, [`super::ended`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::algebra::seqs::lemma_filter_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{self, as_keys, lacks, with_ints};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, over};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{ListKey, MissingKey};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::Call;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::aggs_read::{asked_values, leaves_zeros, lemma_gives_total, read_of};
#[cfg(verus_keep_ghost)]
use super::counts::{lemma_count_told, tells_apart};
#[cfg(verus_keep_ghost)]
use super::ended::{ends_fit, is_end_agg, is_end_name, lemma_end_told, reads_end};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Typing;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::conditions::count_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::data::is_zero;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Ctx, Member, asked_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::{Group, GroupKey, Span, grouped, key_of, with_member};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::is_aggregated;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::outcomes::{self, argument, column, is_total};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::match_by;
#[cfg(verus_keep_ghost)]
use super::meaning::value;
#[cfg(verus_keep_ghost)]
use super::totals::{are_single, is_agg_of, is_same};
#[cfg(verus_keep_ghost)]
use crate::told::gives;
#[cfg(verus_keep_ghost)]
use crate::told::groups::ended::{
    all_any, are_said, as_any, ends_on, is_row_ended, lemma_group_ended, one_said,
};
#[cfg(verus_keep_ghost)]
use crate::told::groups::{
    counted, has_key, in_a_group, is_grouped, is_said, keys_by, keys_in, lemma_one_key_in, read_on,
    rises,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::windowed::{
    lemma_keys_ones, lemma_one_key, lemma_one_present, lemma_whole_ways, ones,
};

verus! {

// ---- The groups of the meaning
/// Whether a row has a key in a window.
pub open spec fn is_in(ctx: Ctx, span: Option<Span>, m: Member, key: GroupKey) -> bool {
    key_of(ctx, span, m) matches Some(k) && k.0 == key
}

/// Whether the `i`th row is one of a window and in the group of a key.
pub open spec fn is_at(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    i: int,
    key: GroupKey,
) -> bool {
    windows[i] == span && is_in(ctx, span, members[i], key)
}

/// The rows, of the first `n`, that are of a window.
pub open spec fn members_at(
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
    span: Option<Span>,
) -> Seq<Member>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let before = members_at(windows, members, (n - 1) as nat, span);
        if windows[n - 1] == span {
            before.push(members[n - 1])
        } else {
            before
        }
    }
}

/// The groups that the pages make of the rows of a window.
pub open spec fn pages(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
) -> Seq<Group> {
    grouped(ctx, span, members_at(windows, members, members.len(), span))
}

/// The numbers of the rows, of the first `n`, that are of a window and in the group of a key.
pub open spec fn rows_with(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
    key: GroupKey,
) -> Seq<int>
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let before = rows_with(ctx, span, windows, members, (n - 1) as nat, key);
        if is_at(ctx, span, windows, members, n - 1, key) {
            before.push(n - 1)
        } else {
            before
        }
    }
}

/// Whether one of some groups has a key.
pub open spec fn has_group(groups: Seq<Group>, key: GroupKey) -> bool {
    exists|h: int| 0 <= h < groups.len() && (#[trigger] groups[h]).key == key
}

/// Whether these are the groups of a window's rows among the first `n`: each has the rows of
/// its key, no two have one key, and every row that has a key has its group.
pub open spec fn are_groups(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
    groups: Seq<Group>,
) -> bool {
    &&& forall|h: int|
        0 <= h < groups.len() ==> {
            let at = rows_with(ctx, span, windows, members, n, (#[trigger] groups[h]).key);
            at.len() > 0 && groups[h].members == at.map_values(|i: int| members[i])
        }
    &&& forall|h: int, j: int|
        0 <= h < j < groups.len() ==> (#[trigger] groups[h]).key != (#[trigger] groups[j]).key
    &&& forall|i: int|
        0 <= i < n && windows[i] == span && (#[trigger] key_of(ctx, span, members[i])) is Some
            ==> has_group(groups, key_of(ctx, span, members[i])->Some_0.0)
}

/// A row more of a new key is a group more.
pub proof fn lemma_new_group(groups: Seq<Group>, key: GroupKey, values: Seq<Value>, m: Member)
    requires
        !has_group(groups, key),
    ensures
        with_member(groups, key, values, m) == seq![Group { key, values, members: seq![m] }]
            + groups,
    decreases groups.len(),
{
    let first = seq![Group { key, values, members: seq![m] }];
    if groups.len() == 0 {
        assert(first + groups =~= first);
    } else {
        let rest = groups.drop_last();
        assert(groups[groups.len() - 1].key != key);
        assert(!has_group(rest, key)) by {
            if has_group(rest, key) {
                let h = choose|h: int| 0 <= h < rest.len() && (#[trigger] rest[h]).key == key;
                assert(groups[h].key == key);
            }
        }
        lemma_new_group(rest, key, values, m);
        assert((first + rest).push(groups.last()) =~= first + groups);
    }
}

/// A row more of a group's key is in that group.
pub proof fn lemma_joins_group(
    groups: Seq<Group>,
    key: GroupKey,
    values: Seq<Value>,
    m: Member,
    h: int,
)
    requires
        0 <= h < groups.len(),
        groups[h].key == key,
        forall|j: int| h < j < groups.len() ==> (#[trigger] groups[j]).key != key,
    ensures
        with_member(groups, key, values, m) == groups.update(
            h,
            Group { members: groups[h].members.push(m), ..groups[h] },
        ),
    decreases groups.len(),
{
    let all = groups.update(h, Group { members: groups[h].members.push(m), ..groups[h] });
    let rest = groups.drop_last();
    if h == groups.len() - 1 {
        assert(with_member(groups, key, values, m) =~= all);
    } else {
        assert(groups[groups.len() - 1].key != key);
        assert forall|j: int| h < j < rest.len() implies (#[trigger] rest[j]).key != key by {
            assert(groups[j].key != key);
        }
        lemma_joins_group(rest, key, values, m, h);
        assert(with_member(groups, key, values, m) =~= all);
    }
}

/// The groups of the pages are those of the keys.
#[verifier::spinoff_prover]
pub proof fn lemma_grouped(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
)
    requires
        n <= members.len(),
        windows.len() == members.len(),
    ensures
        are_groups(
            ctx,
            span,
            windows,
            members,
            n,
            grouped(ctx, span, members_at(windows, members, n, span)),
        ),
    decreases n,
{
    hide(key_of);
    let now = members_at(windows, members, n, span);
    let groups = grouped(ctx, span, now);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_grouped(ctx, span, windows, members, less);
        let before = grouped(ctx, span, members_at(windows, members, less, span));
        let m = members[less as int];
        if windows[less as int] == span {
            assert(now.drop_last() =~= members_at(windows, members, less, span));
            assert(now.last() == m);
        }
        let made = |i: int| members[i];
        match if windows[less as int] == span {
            key_of(ctx, span, m)
        } else {
            None
        } {
            None => {
                assert(groups == before);
                assert forall|h: int| 0 <= h < groups.len() implies rows_with(
                    ctx,
                    span,
                    windows,
                    members,
                    n,
                    (#[trigger] groups[h]).key,
                ) == rows_with(ctx, span, windows, members, less, groups[h].key) by {}
            },
            Some((key, values)) => {
                assert(groups == with_member(before, key, values, m));
                let mine = rows_with(ctx, span, windows, members, less, key);
                assert(rows_with(ctx, span, windows, members, n, key) == mine.push(less as int));
                assert(mine.push(less as int).map_values(made) =~= mine.map_values(made).push(m));
                if has_group(before, key) {
                    let h = choose|h: int|
                        0 <= h < before.len() && (#[trigger] before[h]).key == key;
                    lemma_joins_group(before, key, values, m, h);
                    assert forall|j: int| 0 <= j < groups.len() implies {
                        let at = rows_with(
                            ctx,
                            span,
                            windows,
                            members,
                            n,
                            (#[trigger] groups[j]).key,
                        );
                        at.len() > 0 && groups[j].members == at.map_values(made)
                    } by {
                        assert(groups[j].key == before[j].key);
                        if j != h {
                            assert(before[j].key != key);
                            assert(groups[j] == before[j]);
                        }
                    }
                    assert forall|k: GroupKey| has_group(before, k) implies has_group(
                        groups,
                        k,
                    ) by {
                        let j = choose|j: int|
                            0 <= j < before.len() && (#[trigger] before[j]).key == k;
                        assert(groups[j].key == k);
                    }
                } else {
                    lemma_new_group(before, key, values, m);
                    assert(mine.len() == 0) by {
                        if mine.len() > 0 {
                            lemma_rows_with(ctx, span, windows, members, less, key);
                            assert(mine.contains(mine[0]));
                            assert(has_group(before, key));
                        }
                    }
                    assert(mine =~= Seq::empty());
                    assert(groups[0].members =~= mine.push(less as int).map_values(made));
                    assert forall|j: int| 0 <= j < groups.len() implies {
                        let at = rows_with(
                            ctx,
                            span,
                            windows,
                            members,
                            n,
                            (#[trigger] groups[j]).key,
                        );
                        at.len() > 0 && groups[j].members == at.map_values(made)
                    } by {
                        if j > 0 {
                            assert(groups[j] == before[j - 1]);
                        }
                    }
                    assert forall|h: int, j: int| 0 <= h < j < groups.len() implies (
                    #[trigger] groups[h]).key != (#[trigger] groups[j]).key by {
                        assert(groups[j] == before[j - 1]);
                        if h > 0 {
                            assert(groups[h] == before[h - 1]);
                        }
                    }
                    assert forall|k: GroupKey| has_group(before, k) implies has_group(
                        groups,
                        k,
                    ) by {
                        let j = choose|j: int|
                            0 <= j < before.len() && (#[trigger] before[j]).key == k;
                        assert(groups[j + 1].key == k);
                    }
                    assert(groups[0].key == key);
                }
                assert(has_group(groups, key));
            },
        }
    }
}

/// The rows of a key go up, and are all there are.
proof fn lemma_rows_with(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
    key: GroupKey,
)
    ensures
        rises(rows_with(ctx, span, windows, members, n, key)),
        forall|i: int| #[trigger]
            rows_with(ctx, span, windows, members, n, key).contains(i) <==> 0 <= i < n && is_at(
                ctx,
                span,
                windows,
                members,
                i,
                key,
            ),
    decreases n,
{
    hide(is_at);
    let all = rows_with(ctx, span, windows, members, n, key);
    if n > 0 {
        let less = (n - 1) as nat;
        lemma_rows_with(ctx, span, windows, members, less, key);
        let before = rows_with(ctx, span, windows, members, less, key);
        if is_at(ctx, span, windows, members, n - 1, key) {
            assert forall|i: int| #[trigger]
                all.contains(i) <==> before.contains(i) || i == n - 1 by {
                if before.contains(i) {
                    let k = choose|k: int| 0 <= k < before.len() && before[k] == i;
                    assert(all[k] == i);
                }
                assert(all[all.len() - 1] == n - 1);
            }
            assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i]
                < #[trigger] all[j] by {
                assert(before.contains(before[i]));
                if j < before.len() {
                    assert(all[j] == before[j]);
                }
                assert(all[i] == before[i]);
            }
        }
    }
}

/// Numbers that go up are the same where the same ones are there.
proof fn lemma_one_rise(a: Seq<int>, b: Seq<int>)
    requires
        rises(a),
        rises(b),
        forall|i: int| #[trigger] a.contains(i) <==> b.contains(i),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            assert(b.contains(b[0]));
            assert(a.contains(b[0]));
        }
        assert(a =~= b);
    } else {
        assert(a.contains(a[0]));
        assert(b.len() > 0);
        let (x, y) = (a[a.len() - 1], b[b.len() - 1]);
        assert(a.contains(x) && b.contains(y));
        assert(b.contains(x) && a.contains(y));
        let i = choose|i: int| 0 <= i < b.len() && b[i] == x;
        let j = choose|j: int| 0 <= j < a.len() && a[j] == y;
        assert(x <= y && y <= x) by {
            if i < b.len() - 1 {
                assert(b[i] < b[b.len() - 1]);
            }
            if j < a.len() - 1 {
                assert(a[j] < a[a.len() - 1]);
            }
        }
        let (c, d) = (a.drop_last(), b.drop_last());
        assert forall|k: int| #[trigger] c.contains(k) <==> d.contains(k) by {
            lemma_but_last(a, k);
            lemma_but_last(b, k);
            assert(a.contains(k) <==> b.contains(k));
        }
        lemma_one_rise(c, d);
        assert(a =~= c.push(x));
        assert(b =~= d.push(y));
    }
}

/// Without the last there are those that are not the last.
proof fn lemma_but_last(a: Seq<int>, k: int)
    requires
        rises(a),
        a.len() > 0,
    ensures
        rises(a.drop_last()),
        a.drop_last().contains(k) <==> a.contains(k) && k != a[a.len() - 1],
{
    let c = a.drop_last();
    if c.contains(k) {
        let i = choose|i: int| 0 <= i < c.len() && c[i] == k;
        assert(a[i] == k);
        assert(a[i] < a[a.len() - 1]);
    }
    if a.contains(k) && k != a[a.len() - 1] {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == k;
        assert(c[i] == k);
    }
    assert forall|i: int, j: int| 0 <= i < j < c.len() implies #[trigger] c[i]
        < #[trigger] c[j] by {
        assert(a[i] < a[j]);
    }
}

// ---- The groups of the module
/// The columns of a window among the keys: its start and its end.
pub open spec fn bounds(span: Option<Span>) -> Seq<Value> {
    match span {
        Some(s) => seq![Value::Time(s.start), Value::Time(s.end)],
        None => Seq::empty(),
    }
}

/// Whether two windows have the same ends in them, as those of one `match` do; or neither row
/// has one.
pub open spec fn one_kind(a: Option<Span>, b: Option<Span>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a.with_start == b.with_start && a.with_end == b.with_end,
        (None, None) => true,
        _ => false,
    }
}

/// The key of a group of `match`.
pub open spec fn match_key(span: Option<Span>, values: Seq<Value>) -> GroupKey {
    GroupKey { span, values: as_keys(values), rows: Map::empty(), held: Map::empty() }
}

/// Whether a group is of the events that a row has: a rule's without `match`, and a search's of
/// events. Its key is no value that a row shows.
pub open spec fn is_by_events(ctx: Ctx) -> bool {
    match_by(ctx.query).len() == 0 && !(ctx.base.search && is_aggregated(ctx.query))
}

/// The key of a row that has one.
pub open spec fn key_at(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    i: int,
) -> GroupKey {
    key_of(ctx, windows[i], members[i])->Some_0.0
}

/// Whether the values of a group's key are the values of `match` and the window that the group
/// has, where it is not by the events.
pub open spec fn shows_key(ctx: Ctx, shown: Seq<Value>, g: Group) -> bool {
    is_by_events(ctx) || as_keys(shown) == g.key.values + as_keys(bounds(g.key.span))
}

/// Whether the keys of a row are its values of `match`, which are `many`, and its window. A
/// search that aggregates without `match` has none of either, and one group.
pub open spec fn keyed_as(
    ctx: Ctx,
    span: Option<Span>,
    m: Member,
    values: Seq<Value>,
    many: nat,
) -> bool {
    &&& many <= values.len()
    &&& values == values.take(many as int) + bounds(span)
    &&& is_in(ctx, span, m, match_key(span, values.take(many as int)))
}

/// Two rows have one key in the module exactly where they have in the pages.
proof fn lemma_one_match(a: Seq<Value>, s: Option<Span>, b: Seq<Value>, t: Option<Span>, many: nat)
    requires
        many <= a.len() && many <= b.len(),
        a == a.take(many as int) + bounds(s),
        b == b.take(many as int) + bounds(t),
        one_kind(s, t),
    ensures
        as_keys(a) == as_keys(b) <==> match_key(s, a.take(many as int)) == match_key(
            t,
            b.take(many as int),
        ),
{
    let (x, y) = (a.take(many as int), b.take(many as int));
    if as_keys(a) == as_keys(b) {
        assert(as_keys(x) =~= as_keys(y)) by {
            assert forall|i: int| 0 <= i < many implies as_keys(x)[i] == as_keys(y)[i] by {
                assert(as_keys(a)[i] == as_keys(b)[i]);
            }
        }
        if let (Some(u), Some(v)) = (s, t) {
            assert(a[many as int] == Value::Time(u.start) && a[many as int + 1] == Value::Time(
                u.end,
            ));
            assert(b[many as int] == Value::Time(v.start) && b[many as int + 1] == Value::Time(
                v.end,
            ));
            assert(as_keys(a)[many as int] == as_keys(b)[many as int]);
            assert(as_keys(a)[many as int + 1] == as_keys(b)[many as int + 1]);
        }
    }
    if match_key(s, x) == match_key(t, y) {
        assert(as_keys(a) =~= as_keys(x) + as_keys(bounds(s)));
        assert(as_keys(b) =~= as_keys(y) + as_keys(bounds(t)));
    }
}

/// The key of a row has its window.
proof fn lemma_key_span(ctx: Ctx, span: Option<Span>, m: Member)
    ensures
        key_of(ctx, span, m) matches Some(k) ==> k.0.span == span,
{
}

/// Whether a group of the module's rows and one of the pages' have one key and the same rows.
pub open spec fn same_group(ctx: Ctx, members: Seq<Member>, of: keys::Group, g: Group) -> bool {
    &&& shows_key(ctx, of.values, g)
    &&& g.members == of.rows.map_values(|i: int| members[i])
}

/// Whether a row has a key in its window. One without an event of a thing that `match` groups by
/// has none in the pages.
pub open spec fn keyed_in(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    i: int,
) -> bool {
    key_of(ctx, windows[i], members[i]) is Some
}

/// Whether the keys of the rows that have one in the pages are their values of `match` and the
/// bounds of their windows, or tell their events apart where the groups are of those, and no
/// other row has such keys in the module: it has no value there.
pub open spec fn are_keyed(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    &&& forall|i: int|
        0 <= i < rows.len() && #[trigger] keyed_in(ctx, windows, members, i) && !is_by_events(ctx)
            ==> keyed_as(ctx, windows[i], members[i], values(rows[i].row), many)
    &&& is_by_events(ctx) ==> forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() && #[trigger] keyed_in(ctx, windows, members, i)
            && #[trigger] keyed_in(ctx, windows, members, j) ==> (as_keys(values(rows[i].row))
            == as_keys(values(rows[j].row)) <==> key_at(ctx, windows, members, i) == key_at(
            ctx,
            windows,
            members,
            j,
        ))
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() && #[trigger] keyed_in(ctx, windows, members, i)
            && !#[trigger] keyed_in(ctx, windows, members, j) ==> as_keys(values(rows[i].row))
            != as_keys(values(rows[j].row))
}

/// Whether each group of the module that is of a window, and whose rows have a key in the
/// pages, is one of the pages' for it.
#[verifier::opaque]
pub open spec fn are_pages(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
    groups: Seq<keys::Group>,
    all: Seq<Group>,
) -> bool {
    forall|g: int|
        0 <= g < groups.len() && windows[(#[trigger] groups[g]).rows[0]] == span && keyed_in(
            ctx,
            windows,
            members,
            groups[g].rows[0],
        ) ==> exists|h: int|
            0 <= h < all.len() && same_group(ctx, members, groups[g], #[trigger] all[h])
                && all[h].key == key_at(ctx, windows, members, groups[g].rows[0])
}

/// Whether a row is of a window and has a key there.
pub open spec fn has_key_at(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    i: int,
    span: Option<Span>,
    key: GroupKey,
) -> bool {
    windows[i] == span && keyed_in(ctx, windows, members, i) && key_at(ctx, windows, members, i)
        == key
}

/// Whether a group of the pages in a window is one of the module's, whose first row has its key.
pub open spec fn is_made(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
    groups: Seq<keys::Group>,
    one: Group,
) -> bool {
    exists|g: int|
        0 <= g < groups.len() && same_group(ctx, members, #[trigger] groups[g], one) && has_key_at(
            ctx,
            windows,
            members,
            groups[g].rows[0],
            span,
            one.key,
        )
}

/// Whether each group of the pages is one of the module's.
#[verifier::opaque]
pub open spec fn are_made(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
    groups: Seq<keys::Group>,
    all: Seq<Group>,
) -> bool {
    forall|h: int|
        0 <= h < all.len() ==> is_made(ctx, windows, members, span, groups, #[trigger] all[h])
}

/// Two groups of the module whose first rows have a key are not of one window and one key.
pub proof fn lemma_first_apart(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<keys::Group>,
    g: int,
    h: int,
)
    requires
        members.len() == rows.len(),
        windows.len() == rows.len(),
        is_grouped(rows, keys, groups),
        are_keyed(ctx, windows, members, many, rows, values),
        forall|i: int|
            0 <= i < rows.len() ==> keys((#[trigger] rows[i]).row) == seq![
                ones(values(rows[i].row)),
            ],
        0 <= g < h < groups.len(),
        keyed_in(ctx, windows, members, groups[g].rows[0]),
        keyed_in(ctx, windows, members, groups[h].rows[0]),
    ensures
        windows[groups[g].rows[0]] != windows[groups[h].rows[0]] || key_at(
            ctx,
            windows,
            members,
            groups[g].rows[0],
        ) != key_at(ctx, windows, members, groups[h].rows[0]),
{
    hide(key_of);
    hide(is_by_events);
    let (i, j) = (groups[g].rows[0], groups[h].rows[0]);
    assert(groups[g].rows.contains(i) && groups[h].rows.contains(j));
    let of = |i: int| values(rows[i].row);
    lemma_keys_ones(of(i));
    lemma_keys_ones(of(j));
    assert(keys(rows[i].row)[0] == ones(of(i)));
    assert(keys(rows[j].row)[0] == ones(of(j)));
    assert(as_keys(groups[g].values) != as_keys(groups[h].values));
    assert(as_keys(of(i)) != as_keys(of(j)));
    if windows[i] == windows[j] && !is_by_events(ctx) {
        assert(keyed_as(ctx, windows[i], members[i], of(i), many));
        assert(keyed_as(ctx, windows[j], members[j], of(j), many));
        lemma_one_match(of(i), windows[i], of(j), windows[j], many);
    }
}

/// Rows that have one key each, the values of `match` and the bounds of their window, are put
/// in the groups that the pages make in each window.
#[verifier::spinoff_prover]
pub proof fn lemma_same_groups(
    ctx: Ctx,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    keys: spec_fn(Record) -> Seq<Seq<Value>>,
    groups: Seq<keys::Group>,
)
    requires
        members.len() == rows.len(),
        windows.len() == rows.len(),
        is_grouped(rows, keys, groups),
        are_keyed(ctx, windows, members, many, rows, values),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < rows.len() ==> one_kind(
                #[trigger] windows[i],
                #[trigger] windows[j],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> keys((#[trigger] rows[i]).row) == seq![
                ones(values(rows[i].row)),
            ],
    ensures
        are_pages(ctx, windows, members, span, groups, pages(ctx, windows, members, span)),
        are_made(ctx, windows, members, span, groups, pages(ctx, windows, members, span)),
{
    hide(key_of);
    hide(is_by_events);
    hide(grouped);
    let n = members.len();
    let all = pages(ctx, windows, members, span);
    lemma_grouped(ctx, span, windows, members, n);
    let of = |i: int| values(rows[i].row);
    let mine = |i: int| key_at(ctx, windows, members, i);
    assert forall|i: int, key: GroupKey| 0 <= i < n implies #[trigger] is_at(
        ctx,
        span,
        windows,
        members,
        i,
        key,
    ) == (windows[i] == span && keyed_in(ctx, windows, members, i) && key == mine(i)) by {}
    // A row is in a group of the module where its key is that of the group's.
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < n && as_keys(of(i)) == as_keys(groups[g].values)) by {
        if 0 <= i < n {
            lemma_keys_ones(of(i));
            assert(keys(rows[i].row) == seq![ones(of(i))]);
            assert(keys(rows[i].row)[0] == ones(of(i)));
        }
    }
    assert forall|g: int, h: int, i: int|
        0 <= g < groups.len() && 0 <= h < all.len() && #[trigger] groups[g].rows.contains(i)
            && windows[i] == span && keyed_in(ctx, windows, members, i) && (#[trigger] all[h]).key
            == mine(i) implies same_group(ctx, members, groups[g], all[h]) && is_at(
        ctx,
        span,
        windows,
        members,
        groups[g].rows[0],
        all[h].key,
    ) by {
        lemma_rows_with(ctx, span, windows, members, n, all[h].key);
        let at = rows_with(ctx, span, windows, members, n, all[h].key);
        assert(is_by_events(ctx) || keyed_as(
            ctx,
            windows[i],
            members[i],
            values(rows[i].row),
            many,
        ));
        assert forall|j: int| #[trigger] groups[g].rows.contains(j) <==> at.contains(j) by {
            if 0 <= j < n && keyed_in(ctx, windows, members, j) {
                assert(one_kind(windows[j], windows[i]));
                if !is_by_events(ctx) {
                    assert(keyed_as(ctx, windows[j], members[j], values(rows[j].row), many));
                    lemma_one_match(of(j), windows[j], of(i), windows[i], many);
                }
                assert(is_at(ctx, span, windows, members, j, all[h].key) == (windows[j] == span
                    && all[h].key == mine(j)));
                lemma_key_span(ctx, windows[j], members[j]);
                lemma_key_span(ctx, windows[i], members[i]);
                assert(mine(j) == mine(i) ==> windows[j] == windows[i]);
            }
        }
        lemma_one_rise(groups[g].rows, at);
        assert(groups[g].rows.contains(groups[g].rows[0]));
        assert(at.contains(groups[g].rows[0]));
        if !is_by_events(ctx) {
            assert(as_keys(of(i)) =~= as_keys(of(i).take(many as int)) + as_keys(bounds(span)));
        }
    }
    assert(are_pages(ctx, windows, members, span, groups, all)) by {
        reveal(are_pages);
        assert forall|g: int|
            0 <= g < groups.len() && windows[(#[trigger] groups[g]).rows[0]] == span && keyed_in(
                ctx,
                windows,
                members,
                groups[g].rows[0],
            ) implies exists|h: int|
            0 <= h < all.len() && same_group(ctx, members, groups[g], #[trigger] all[h])
                && all[h].key == key_at(ctx, windows, members, groups[g].rows[0]) by {
            let i = groups[g].rows[0];
            assert(groups[g].rows.contains(i));
            assert(is_at(ctx, span, windows, members, i, mine(i)));
            assert(key_of(ctx, span, members[i]) is Some);
            assert(has_group(all, mine(i)));
            let h = choose|h: int| 0 <= h < all.len() && (#[trigger] all[h]).key == mine(i);
            assert(same_group(ctx, members, groups[g], all[h]));
        }
    }
    assert(are_made(ctx, windows, members, span, groups, all)) by {
        reveal(are_made);
        assert forall|h: int| 0 <= h < all.len() implies is_made(
            ctx,
            windows,
            members,
            span,
            groups,
            #[trigger] all[h],
        ) by {
            lemma_rows_with(ctx, span, windows, members, n, all[h].key);
            let at = rows_with(ctx, span, windows, members, n, all[h].key);
            let i = at[0];
            assert(at.contains(i));
            assert(is_at(ctx, span, windows, members, i, all[h].key));
            assert(all[h].key == mine(i));
            assert(keys(rows[i].row)[0] == ones(of(i)));
            assert(in_a_group(groups, keys(rows[i].row)[0]));
            lemma_keys_ones(of(i));
            let g = choose|g: int|
                0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(
                    ones(of(i)),
                );
            assert(groups[g].rows.contains(i));
            assert(same_group(ctx, members, groups[g], all[h]));
            let first = groups[g].rows[0];
            assert(is_at(ctx, span, windows, members, first, all[h].key));
            assert(all[h].key == mine(first));
        }
    }
}

// ---- What the aggregates read
/// Whether a function of `outcome` reads a value of a row: one that has events for it, and is
/// no zero where the function leaves those out.
pub open spec fn is_read(ctx: Ctx, m: Member, call: Call) -> bool {
    argument(call, 0) matches Some(arg) && outcomes::counted(ctx, m, arg) && !(call.name@
        == "window.avg"@ && leaves_zeros(call) && is_zero(
        value_read(ctx, m, call),
        Typing::Unknown,
    ))
}

/// Whether an aggregate with this condition, or with none, reads a row.
pub open spec fn passes(only: Option<spec_fn(Record) -> bool>, row: Record) -> bool {
    match only {
        Some(says) => says(row),
        None => true,
    }
}

/// The value that it reads there.
pub open spec fn value_read(ctx: Ctx, m: Member, call: Call) -> Value {
    match argument(call, 0) {
        Some(arg) => value(asked_of(ctx, m), arg, 0),
        None => Value::Missing,
    }
}

/// What is left out by one test and then by another is left out by both.
proof fn lemma_twice<A>(s: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    ensures
        s.filter(f).filter(g) == s.filter(|x: A| f(x) && g(x)),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let rest = s.drop_last();
        lemma_twice(rest, f, g);
        if f(s.last()) {
            assert(rest.filter(f).push(s.last()).drop_last() =~= rest.filter(f));
        }
    }
}

/// The values that a function has to read are those of the rows that it reads.
proof fn lemma_asked_values(ctx: Ctx, members: Seq<Member>, call: Call)
    requires
        argument(call, 0) is Some,
    ensures
        asked_values(ctx, members, call) == members.filter(
            |m: Member| is_read(ctx, m, call),
        ).map_values(|m: Member| value_read(ctx, m, call)),
{
    let arg = argument(call, 0)->Some_0;
    let made = |m: Member| value_read(ctx, m, call);
    let there = |m: Member| outcomes::counted(ctx, m, arg);
    let reads = |m: Member| is_read(ctx, m, call);
    let all = column(ctx, members, argument(call, 0));
    let kept = members.filter(there);
    assert(all =~= kept.map_values(made));
    if call.name@ == "window.avg"@ && leaves_zeros(call) {
        let some = |v: Value| !is_zero(v, Typing::Unknown);
        lemma_filter_map(kept, made, some);
        lemma_twice(members, there, |m: Member| some(made(m)));
        let both = |m: Member| there(m) && (|m: Member| some(made(m)))(m);
        assert(both =~= reads);
    } else {
        assert(there =~= reads);
    }
}

/// Whether the rows below the `group` are those of the pages: one for each, in one order, with
/// the values of `match`, which are `many`, and the bounds of its window for its keys.
pub open spec fn rows_fit(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
) -> bool {
    &&& members.len() == rows.len()
    &&& windows.len() == rows.len()
    &&& are_keyed(ctx, windows, members, many, rows, values)
    &&& forall|i: int, j: int|
        0 <= i < rows.len() && 0 <= j < rows.len() ==> one_kind(
            #[trigger] windows[i],
            #[trigger] windows[j],
        )
}

/// What an aggregate of the `group` is in the pages.
pub ghost enum Aim {
    /// What a function of `outcome` gives.
    Total(Call),
    /// What `#name` counts in `condition`.
    Count(Text),
    /// Something that nothing here speaks of.
    Open,
}

/// Whether an aggregate is the one that the lowering makes of what it is in the pages, and has
/// below the `group` what that reads: of a function its value on each row, where the aggregate
/// reads a row exactly where the function does. It is asked of each aggregate by itself.
pub open spec fn reads_aim(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    w: World,
    aim: Aim,
    a: means::Aggregate,
    read: Option<spec_fn(Record) -> Value>,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
) -> bool {
    match aim {
        Aim::Total(call) => if is_end_name(call.name@) {
            &&& is_end_agg(w, call, a)
            &&& read is Some
            &&& reads_end(ctx, members, rows, call, read->Some_0, by, only)
        } else {
            &&& is_agg_of(ctx.base.env, ctx.base.search, call.name@, a)
            &&& argument(call, 0) is Some
            &&& read is Some
            &&& forall|i: int|
                0 <= i < rows.len() ==> {
                    &&& (read->Some_0)((#[trigger] rows[i]).row) == value_read(
                        ctx,
                        members[i],
                        call,
                    )
                    &&& is_read(ctx, members[i], call) == passes(only, rows[i].row)
                }
        },
        Aim::Count(name) => {
            &&& a.agg is Distinct
            &&& read is Some
            &&& tells_apart(ctx, members, rows, name, read->Some_0, only)
        },
        Aim::Open => true,
    }
}

/// Whether the values that a function reads of a group are ones for which the lowering gives
/// what the pages say ([`is_same`]).
pub open spec fn values_fit(ctx: Ctx, members: Seq<Member>, call: Call) -> bool {
    if is_end_name(call.name@) {
        ends_fit(ctx, members, call)
    } else {
        let xs = asked_values(ctx, members, call);
        are_single(xs) && is_same(call.name@, xs)
    }
}

/// Whether a value is what the pages say that an aggregate gives of the rows of a group, where
/// this group has values for which the lowering gives that.
pub open spec fn is_told(ctx: Ctx, members: Seq<Member>, aim: Aim, v: Value) -> bool {
    match aim {
        Aim::Total(call) => values_fit(ctx, members, call) ==> is_total(ctx, members, call, v),
        Aim::Count(name) => v == Value::Int(count_of(ctx, members, name) as int),
        Aim::Open => true,
    }
}

/// The columns of a group's keys.
pub open spec fn keys_shown(names: Seq<Text>, shown: Seq<Value>) -> Record {
    over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(shown[c]))))
}

/// Whether a row shows a group of the pages: its values of `match` and its window under their
/// names, whatever the aggregates are, and under each aggregate's what [`is_told`] says of it.
pub open spec fn shows_group(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    g: Group,
    t: Tuple,
) -> bool {
    exists|shown: Seq<Value>, said: Seq<Value>|
        #![trigger shown.len(), said.len()]
        shows_key(ctx, shown, g) && said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(ctx, g.members, aims[k], #[trigger] said[k])) && t.row
            == over(
            keys_shown(names, shown),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        )
}

/// The rows of a group of the module, as an aggregate reads them, have the values that the
/// function reads in the group of the pages.
proof fn lemma_reads_group(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    at: Seq<int>,
    call: Call,
    read: spec_fn(Record) -> Value,
    only: Option<spec_fn(Record) -> bool>,
)
    requires
        members.len() == rows.len(),
        argument(call, 0) is Some,
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> {
                &&& read((#[trigger] rows[i]).row) == value_read(ctx, members[i], call)
                &&& is_read(ctx, members[i], call) == passes(only, rows[i].row)
            },
    ensures
        asked_values(ctx, at.map_values(|i: int| members[i]), call) == read_of(
            rows,
            counted(rows, at, only),
            read,
        ),
    decreases at.len(),
{
    let made = |i: int| members[i];
    let reads = |m: Member| is_read(ctx, m, call);
    let worth = |m: Member| value_read(ctx, m, call);
    lemma_asked_values(ctx, at.map_values(made), call);
    lemma_filter_map(at, made, reads);
    let kept = at.filter(|i: int| reads(made(i)));
    lemma_reads_some(at, rows.len(), |i: int| reads(made(i)), only, rows);
    assert(kept == counted(rows, at, only));
    assert(kept.map_values(made).map_values(worth) =~= read_of(rows, kept, read)) by {
        assert forall|k: int| 0 <= k < kept.len() implies worth(made(#[trigger] kept[k])) == read(
            rows[kept[k]].row,
        ) by {
            opentide_semantics::algebra::seqs::lemma_filter_has(
                at,
                |i: int| reads(made(i)),
                kept[k],
            );
            assert(kept.contains(kept[k]));
            let i = choose|i: int| 0 <= i < at.len() && at[i] == kept[k];
            assert(0 <= at[i] < rows.len());
        }
    }
}

/// Two tests that say the same of the rows there are leave the same.
pub(super) proof fn lemma_reads_some(
    at: Seq<int>,
    len: nat,
    f: spec_fn(int) -> bool,
    only: Option<spec_fn(Record) -> bool>,
    rows: Table,
)
    requires
        len == rows.len(),
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < len,
        forall|i: int| 0 <= i < len ==> f(i) == passes(only, (#[trigger] rows[i]).row),
    ensures
        at.filter(f) == counted(rows, at, only),
    decreases at.len(),
{
    reveal(Seq::filter);
    if at.len() > 0 {
        let rest = at.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies 0 <= #[trigger] rest[i] < len by {
            assert(rest[i] == at[i]);
        }
        lemma_reads_some(rest, len, f, only, rows);
        let x = at[at.len() - 1];
        assert(0 <= x < len);
        assert(f(x) == passes(only, rows[x].row));
        assert(rest.push(x) =~= at);
    }
}

/// What an aggregate says of the rows of a group is what the pages say of it.
#[verifier::spinoff_prover]
proof fn lemma_told(
    ctx: Ctx,
    members: Seq<Member>,
    rows: Table,
    at: Seq<int>,
    w: World,
    aim: Aim,
    a: means::Aggregate,
    read: Option<spec_fn(Record) -> Value>,
    by: spec_fn(Record) -> Seq<Value>,
    only: Option<spec_fn(Record) -> bool>,
    v: Value,
)
    requires
        w.env == ctx.base.env,
        members.len() == rows.len(),
        reads_aim(ctx, members, rows, w, aim, a, read, by, only),
        forall|i: int| 0 <= i < at.len() ==> 0 <= #[trigger] at[i] < rows.len(),
        one_said(w, a, rows, counted(rows, at, only), read, by, v),
    ensures
        is_told(ctx, at.map_values(|i: int| members[i]), aim, v),
{
    hide(is_total);
    hide(is_agg_of);
    hide(is_same);
    hide(asked_values);
    hide(is_said);
    hide(is_end_agg);
    hide(is_read);
    hide(value_read);
    hide(tells_apart);
    hide(count_of);
    if let Aim::Count(name) = aim {
        assert(as_any(a) == a);
        assert(read == Some(read->Some_0));
        lemma_count_told(ctx, members, rows, at, name, a, read->Some_0, only, v);
    }
    if let Aim::Total(call) = aim {
        let of = at.map_values(|i: int| members[i]);
        if values_fit(ctx, of, call) && is_end_name(call.name@) {
            lemma_end_told(ctx, members, w, rows, at, call, a, read->Some_0, by, only, v);
        } else if values_fit(ctx, of, call) {
            let value = read->Some_0;
            lemma_reads_group(ctx, members, rows, at, call, value, only);
            assert(as_any(a) == a) by {
                reveal(is_agg_of);
            }
            assert(read == Some(value));
            lemma_gives_total(ctx, of, call, a, rows, counted(rows, at, only), value, v);
        }
    }
}

/// The row of a group of the module shows the group of the pages that has its rows.
#[verifier::spinoff_prover]
proof fn lemma_shows(
    ctx: Ctx,
    w: World,
    members: Seq<Member>,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    of: keys::Group,
    g: Group,
    t: Tuple,
)
    requires
        w.env == ctx.base.env,
        members.len() == rows.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims[k],
                #[trigger] aggs[k],
                read[k],
                placed[k],
                only[k],
            ),
        forall|i: int| 0 <= i < of.rows.len() ==> 0 <= #[trigger] of.rows[i] < rows.len(),
        same_group(ctx, members, of, g),
        is_row_ended(w, rows, names, aggs, read, placed, only, of, t),
    ensures
        shows_group(ctx, names, aggs, aims, g, t),
{
    hide(is_told);
    hide(reads_aim);
    hide(shows_key);
    hide(one_said);
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && are_said(w, rows, aggs, read, placed, only, of.rows, said)
            && t.row == over(
            over(Seq::empty(), Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c])))),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert forall|k: int| 0 <= k < aggs.len() implies is_told(
        ctx,
        g.members,
        aims[k],
        #[trigger] said[k],
    ) by {
        assert(reads_aim(ctx, members, rows, w, aims[k], aggs[k], read[k], placed[k], only[k]));
        lemma_told(
            ctx,
            members,
            rows,
            of.rows,
            w,
            aims[k],
            aggs[k],
            read[k],
            placed[k],
            only[k],
            said[k],
        );
    }
    assert(shows_key(ctx, of.values, g));
    let shown = of.values;
    assert(shown.len() == of.values.len() && said.len() == aggs.len());
    assert(keys_shown(names, shown) =~= over(
        Seq::empty(),
        Seq::new(names.len(), |c: int| (names[c], with_ints(of.values[c]))),
    ));
}

/// Whether a row shows one of the groups of the pages.
pub open spec fn shows_some(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    all: Seq<Group>,
    t: Tuple,
) -> bool {
    exists|h: int| 0 <= h < all.len() && shows_group(ctx, names, aggs, aims, #[trigger] all[h], t)
}

/// Whether a row shows the one of the groups of the pages that has a key.
pub open spec fn shows_keyed(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    all: Seq<Group>,
    key: GroupKey,
    t: Tuple,
) -> bool {
    exists|h: int|
        0 <= h < all.len() && (#[trigger] all[h]).key == key && shows_group(
            ctx,
            names,
            aggs,
            aims,
            all[h],
            t,
        )
}

/// Whether the rows of the `group` and the groups of the pages are one for one: `first` has for
/// each row a joined row of its group. A row whose joined row has a key in the pages shows the
/// group of that key in that window, no two are of one window and one key, and each group of
/// each window has its row. The others are of rows that have no key in the pages.
pub open spec fn one_each(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    out: Table,
    first: Seq<int>,
) -> bool {
    &&& first.len() == out.len()
    &&& forall|n: int| 0 <= n < out.len() ==> 0 <= #[trigger] first[n] < rows.len()
    &&& forall|n: int|
        0 <= n < out.len() ==> if keyed_in(ctx, windows, members, first[n]) {
            shows_keyed(
                ctx,
                names,
                aggs,
                aims,
                pages(ctx, windows, members, windows[first[n]]),
                key_at(ctx, windows, members, first[n]),
                #[trigger] out[n],
            )
        } else {
            is_odd(ctx, names, windows, members, rows, values, out[n])
        }
    &&& forall|n: int, m: int|
        0 <= n < m < out.len() && keyed_in(ctx, windows, members, #[trigger] first[n]) && keyed_in(
            ctx,
            windows,
            members,
            #[trigger] first[m],
        ) ==> windows[first[n]] != windows[first[m]] || key_at(ctx, windows, members, first[n])
            != key_at(ctx, windows, members, first[m])
    &&& forall|span: Option<Span>| #[trigger]
        have_rows(ctx, windows, members, span, first, pages(ctx, windows, members, span))
}

/// Whether each group of the pages in a window has a joined row of its own.
pub open spec fn have_rows(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
    first: Seq<int>,
    all: Seq<Group>,
) -> bool {
    forall|h: int|
        0 <= h < all.len() ==> has_row(ctx, windows, members, span, first, (#[trigger] all[h]).key)
}

/// Whether one of some joined rows is of a window and has a key there.
pub open spec fn has_row(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    span: Option<Span>,
    first: Seq<int>,
    key: GroupKey,
) -> bool {
    exists|n: int|
        0 <= n < first.len() && has_key_at(ctx, windows, members, #[trigger] first[n], span, key)
}

/// Whether one of the rows shows a group of the pages.
pub open spec fn is_shown(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    g: Group,
    out: Table,
) -> bool {
    exists|n: int| 0 <= n < out.len() && shows_group(ctx, names, aggs, aims, g, #[trigger] out[n])
}

/// Whether a row shows one of the groups that the pages make in a window.
pub open spec fn shows_one(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    row: Tuple,
) -> bool {
    exists|span: Option<Span>|
        shows_some(ctx, names, aggs, aims, #[trigger] pages(ctx, windows, members, span), row)
}

/// Whether a row is of rows that have no key in the pages, with the keys of such a row.
pub open spec fn is_odd(
    ctx: Ctx,
    names: Seq<Text>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    t: Tuple,
) -> bool {
    exists|i: int, rest: Record|
        0 <= i < rows.len() && !#[trigger] keyed_in(ctx, windows, members, i) && t.row
            == #[trigger] over(keys_shown(names, ones(values(rows[i].row))), rest)
}

/// Whether each row of the `group` shows one of the groups that the pages make in a window, or
/// is of rows that have no key in the pages, which leave them out.
pub open spec fn rows_show(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    out: Table,
) -> bool {
    forall|n: int|
        0 <= n < out.len() ==> is_odd(ctx, names, windows, members, rows, values, out[n])
            || shows_one(ctx, names, aggs, aims, windows, members, #[trigger] out[n])
}

/// Whether each group of the pages is shown by a row.
pub open spec fn groups_shown(
    ctx: Ctx,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    all: Seq<Group>,
    out: Table,
) -> bool {
    forall|h: int| 0 <= h < all.len() ==> is_shown(ctx, names, aggs, aims, #[trigger] all[h], out)
}

/// The first row of each group of the module.
pub open spec fn firsts(groups: Seq<keys::Group>) -> Seq<int> {
    groups.map_values(|of: keys::Group| of.rows[0])
}

/// The rows of all the groups of the module show the groups of the pages.
#[verifier::spinoff_prover]
proof fn lemma_rows_show(
    ctx: Ctx,
    w: World,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: spec_fn(Record) -> Seq<Value>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    aims: Seq<Aim>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<keys::Group>,
    all: Seq<Group>,
    out: Table,
)
    requires
        w.env == ctx.base.env,
        rows_fit(ctx, windows, members, many, rows, values),
        is_grouped(rows, by, groups),
        aims.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims[k],
                #[trigger] aggs[k],
                read[k],
                placed[k],
                only[k],
            ),
        members.len() == rows.len(),
        out.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_row_ended(
                w,
                rows,
                names,
                aggs,
                read,
                placed,
                only,
                groups[g],
                #[trigger] out[g],
            ),
        are_pages(ctx, windows, members, span, groups, all),
        are_made(ctx, windows, members, span, groups, all),
    ensures
        forall|n: int|
            0 <= n < out.len() && windows[groups[n].rows[0]] == span && keyed_in(
                ctx,
                windows,
                members,
                groups[n].rows[0],
            ) ==> shows_keyed(
                ctx,
                names,
                aggs,
                aims,
                all,
                key_at(ctx, windows, members, groups[n].rows[0]),
                #[trigger] out[n],
            ),
        groups_shown(ctx, names, aggs, aims, all, out),
        have_rows(ctx, windows, members, span, firsts(groups), all),
{
    hide(key_of);
    hide(reads_aim);
    hide(shows_group);
    hide(is_row_ended);
    hide(same_group);
    hide(rows_fit);
    assert forall|g: int, h: int|
        0 <= g < groups.len() && 0 <= h < all.len() && #[trigger] same_group(
            ctx,
            members,
            groups[g],
            all[h],
        ) implies shows_group(ctx, names, aggs, aims, all[h], out[g]) by {
        assert forall|i: int| 0 <= i < groups[g].rows.len() implies 0
            <= #[trigger] groups[g].rows[i] < rows.len() by {
            assert(groups[g].rows.contains(groups[g].rows[i]));
        }
        lemma_shows(
            ctx,
            w,
            members,
            rows,
            names,
            aggs,
            aims,
            read,
            placed,
            only,
            groups[g],
            all[h],
            out[g],
        );
    }
    assert forall|n: int|
        0 <= n < out.len() && windows[groups[n].rows[0]] == span && keyed_in(
            ctx,
            windows,
            members,
            groups[n].rows[0],
        ) implies shows_keyed(
        ctx,
        names,
        aggs,
        aims,
        all,
        key_at(ctx, windows, members, groups[n].rows[0]),
        #[trigger] out[n],
    ) by {
        reveal(are_pages);
        assert(groups[n] == groups[n]);
        let h = choose|h: int|
            0 <= h < all.len() && same_group(ctx, members, groups[n], #[trigger] all[h])
                && all[h].key == key_at(ctx, windows, members, groups[n].rows[0]);
        assert(shows_group(ctx, names, aggs, aims, all[h], out[n]));
    }
    assert forall|h: int| 0 <= h < all.len() implies is_shown(
        ctx,
        names,
        aggs,
        aims,
        #[trigger] all[h],
        out,
    ) by {
        reveal(are_made);
        assert(is_made(ctx, windows, members, span, groups, all[h]));
        let g = choose|g: int|
            0 <= g < groups.len() && same_group(ctx, members, #[trigger] groups[g], all[h]);
        assert(shows_group(ctx, names, aggs, aims, all[h], out[g]));
    }
    assert forall|h: int| 0 <= h < all.len() implies has_row(
        ctx,
        windows,
        members,
        span,
        firsts(groups),
        (#[trigger] all[h]).key,
    ) by {
        reveal(are_made);
        assert(is_made(ctx, windows, members, span, groups, all[h]));
        let g = choose|g: int|
            0 <= g < groups.len() && same_group(ctx, members, #[trigger] groups[g], all[h])
                && has_key_at(ctx, windows, members, groups[g].rows[0], span, all[h].key);
        assert(firsts(groups)[g] == groups[g].rows[0]);
    }
}

/// The groups of one window are those of the module that have it.
#[verifier::spinoff_prover]
proof fn lemma_span_shown(
    ctx: Ctx,
    w: World,
    span: Option<Span>,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    rows: Table,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    values: spec_fn(Record) -> Seq<Value>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    aims: Seq<Aim>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<keys::Group>,
    out: Table,
)
    requires
        w.env == ctx.base.env,
        rows_fit(ctx, windows, members, many, rows, values),
        is_grouped(rows, by, groups),
        aims.len() == aggs.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> reads_aim(
                ctx,
                members,
                rows,
                w,
                aims[k],
                #[trigger] aggs[k],
                read[k],
                placed[k],
                only[k],
            ),
        out.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_row_ended(
                w,
                rows,
                names,
                aggs,
                read,
                placed,
                only,
                groups[g],
                #[trigger] out[g],
            ),
        forall|i: int|
            0 <= i < rows.len() ==> by((#[trigger] rows[i]).row) == seq![ones(values(rows[i].row))],
    ensures
        groups_shown(ctx, names, aggs, aims, pages(ctx, windows, members, span), out),
        forall|n: int|
            0 <= n < out.len() && windows[groups[n].rows[0]] == span && keyed_in(
                ctx,
                windows,
                members,
                groups[n].rows[0],
            ) ==> shows_keyed(
                ctx,
                names,
                aggs,
                aims,
                pages(ctx, windows, members, span),
                key_at(ctx, windows, members, groups[n].rows[0]),
                #[trigger] out[n],
            ),
        have_rows(ctx, windows, members, span, firsts(groups), pages(ctx, windows, members, span)),
{
    hide(pages);
    hide(reads_aim);
    hide(is_row_ended);
    hide(is_grouped);
    hide(are_keyed);
    lemma_same_groups(ctx, span, windows, members, many, rows, values, by, groups);
    lemma_rows_show(
        ctx,
        w,
        span,
        windows,
        members,
        many,
        rows,
        names,
        aggs,
        values,
        by,
        aims,
        read,
        placed,
        only,
        groups,
        pages(ctx, windows, members, span),
        out,
    );
}

/// A group whose first row has no key in the pages has the keys of that row.
proof fn lemma_is_odd(
    ctx: Ctx,
    w: World,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
    by: spec_fn(Record) -> Seq<Seq<Value>>,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    groups: Seq<keys::Group>,
    g: int,
    t: Tuple,
)
    requires
        w.env == ctx.base.env,
        is_grouped(rows, by, groups),
        0 <= g < groups.len(),
        !keyed_in(ctx, windows, members, groups[g].rows[0]),
        is_row_ended(w, rows, names, aggs, read, placed, only, groups[g], t),
        forall|i: int|
            0 <= i < rows.len() ==> by((#[trigger] rows[i]).row) == seq![ones(values(rows[i].row))],
    ensures
        is_odd(ctx, names, windows, members, rows, values, t),
{
    let i = groups[g].rows[0];
    assert(groups[g].rows.contains(i));
    assert(by(rows[i].row).contains(groups[g].values));
    assert(by(rows[i].row) == seq![ones(values(rows[i].row))]);
    assert(groups[g].values == ones(values(rows[i].row)));
    let said = choose|said: Seq<Value>|
        #![trigger said.len()]
        said.len() == aggs.len() && are_said(
            w,
            rows,
            aggs,
            read,
            placed,
            only,
            groups[g].rows,
            said,
        ) && t.row == over(
            over(
                Seq::empty(),
                Seq::new(names.len(), |c: int| (names[c], with_ints(groups[g].values[c]))),
            ),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    assert(said.len() == aggs.len());
    let rest = Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k]));
    assert(t.row == over(keys_shown(names, ones(values(rows[i].row))), rest));
}

/// With `missing_key` of `drop` too a row that has a value of each key has the one of its values.
proof fn lemma_one_key_there(values: Seq<Value>)
    requires
        !lacks(ones(values)),
    ensures
        keys_in(MissingKey::Drop, ListKey::Whole, values) == seq![ones(values)],
{
    let row = ones(values);
    lemma_whole_ways(ListKey::Whole, values);
    lemma_one_key(row);
    lemma_one_present(row, |k: Seq<Value>| !lacks(k));
}

/// A `group` by the values of `match` and the bounds of the window gives a row for each group
/// that the pages make in each window, with its key, and no other but for rows that have no key
/// in the pages. That holds whatever the aggregates are. Under each aggregate that is told of
/// ([`reads_aim`]) it has a value that the pages allow for the function over the rows of the
/// group, if the function has values there that the lowering gives that for ([`values_fit`]): it
/// is asked of each aggregate and of each group by itself. The rows and the groups of the pages
/// are one for one ([`one_each`]). `many` is how many things `match` groups by. A search that aggregates
/// without `match` has no key and one group, of all the rows; of a rule without `match`, whose
/// groups are of the events that a row has, the columns of the keys are not spoken of.
#[verifier::spinoff_prover]
pub proof fn lemma_group_gives(
    ctx: Ctx,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    many: nat,
    w: World,
    p: means::Plan,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
    aims: Seq<Aim>,
    read: Seq<Option<spec_fn(Record) -> Value>>,
    placed: Seq<spec_fn(Record) -> Seq<Value>>,
    only: Seq<Option<spec_fn(Record) -> bool>>,
    good: spec_fn(Record) -> bool,
    rows: Table,
)
    requires
        w.env == ctx.base.env,
        p matches means::Plan::Group { input, names, keys, aggs, max_groups, .. } && {
            &&& names.len() == keys.terms.len() && (names.len() > 0 || rows.len() > 0)
            &&& max_groups is None
            &&& taken(w.env, keys.list) is Whole
            &&& keys.missing matches Some(missing) ==> taken(w.env, missing) is Same || (taken(
                w.env,
                missing,
            ) is Drop && forall|i: int|
                0 <= i < rows.len() ==> !lacks(ones(values((#[trigger] rows[i]).row))))
            &&& forall|here: Scope, k: int|
                within(here, at) && good(here.row) && 0 <= k < keys.terms.len()
                    ==> #[trigger] gives(w, keys.terms[k], here, values(here.row)[k])
            &&& forall|row: Record| (#[trigger] values(row)).len() == keys.terms.len()
            &&& read_on(w, all_any(aggs), at, read, only, good)
            &&& ends_on(w, aggs, at, placed, good)
            &&& table(w, *input, at.part(0)) == Ok::<Table, Stop>(rows)
            &&& aims.len() == aggs.len()
            &&& forall|k: int|
                0 <= k < aggs.len() ==> reads_aim(
                    ctx,
                    members,
                    rows,
                    w,
                    aims[k],
                    #[trigger] aggs[k],
                    read[k],
                    placed[k],
                    only[k],
                )
        },
        forall|i: int| 0 <= i < rows.len() ==> good(#[trigger] rows[i].row),
        rows_fit(ctx, windows, members, many, rows, values),
    ensures
        p matches means::Plan::Group { names, aggs, .. } && table(w, p, at) matches Ok(out)
            && rows_show(ctx, names, aggs, aims, windows, members, rows, values, out) && forall|
            span: Option<Span>,
        |
            groups_shown(
                ctx,
                names,
                aggs,
                aims,
                #[trigger] pages(ctx, windows, members, span),
                out,
            ),
        table(w, p, at) matches Ok(out) && exists|first: Seq<int>|
            #![trigger first.len()]
            one_each(
                ctx,
                p->Group_names,
                p->Group_aggs,
                aims,
                windows,
                members,
                rows,
                values,
                out,
                first,
            ),
{
    hide(pages);
    hide(reads_aim);
    hide(shows_keyed);
    hide(have_rows);
    hide(is_odd);
    hide(shows_group);
    hide(key_of);
    hide(is_row_ended);
    hide(is_grouped);
    hide(rows_fit);
    hide(read_on);
    hide(ends_on);
    hide(groups_shown);
    lemma_group_ended(w, p, at, values, read, placed, only, good, rows);
    if let means::Plan::Group { names, keys, aggs, on_empty, .. } = p {
        let out = table(w, p, at)->Ok_0;
        let by = keys_by(w.env, keys, values);
        let groups = choose|groups: Seq<keys::Group>|
            #![trigger groups.len()]
            {
                &&& out.len() == groups.len()
                &&& is_grouped(rows, by, groups)
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_row_ended(
                        w,
                        rows,
                        names,
                        aggs,
                        read,
                        placed,
                        only,
                        groups[g],
                        #[trigger] out[g],
                    )
            };
        assert forall|i: int| 0 <= i < rows.len() implies by((#[trigger] rows[i]).row) == seq![
            ones(values(rows[i].row)),
        ] by {
            lemma_one_key_in(values(rows[i].row));
            if keys.missing is Some && taken(w.env, keys.missing->0) is Drop {
                lemma_one_key_there(values(rows[i].row));
            }
        }
        assert forall|span: Option<Span>|
            groups_shown(ctx, names, aggs, aims, #[trigger] pages(ctx, windows, members, span), out)
                && have_rows(
                ctx,
                windows,
                members,
                span,
                firsts(groups),
                pages(ctx, windows, members, span),
            ) && forall|n: int|
                0 <= n < out.len() && windows[groups[n].rows[0]] == span && keyed_in(
                    ctx,
                    windows,
                    members,
                    groups[n].rows[0],
                ) ==> shows_keyed(
                    ctx,
                    names,
                    aggs,
                    aims,
                    pages(ctx, windows, members, span),
                    key_at(ctx, windows, members, groups[n].rows[0]),
                    #[trigger] out[n],
                ) by {
            assert(rows_fit(ctx, windows, members, many, rows, values));
            lemma_span_shown(
                ctx,
                w,
                span,
                windows,
                members,
                many,
                rows,
                names,
                aggs,
                values,
                by,
                aims,
                read,
                placed,
                only,
                groups,
                out,
            );
        }
        assert forall|n: int| 0 <= n < out.len() implies is_odd(
            ctx,
            names,
            windows,
            members,
            rows,
            values,
            out[n],
        ) || shows_one(ctx, names, aggs, aims, windows, members, #[trigger] out[n]) by {
            let i = groups[n].rows[0];
            let span = windows[i];
            if keyed_in(ctx, windows, members, i) {
                let all = pages(ctx, windows, members, span);
                let key = key_at(ctx, windows, members, i);
                assert(shows_keyed(ctx, names, aggs, aims, all, key, out[n]));
                assert(shows_some(ctx, names, aggs, aims, all, out[n])) by {
                    reveal(shows_keyed);
                }
            } else {
                lemma_is_odd(
                    ctx,
                    w,
                    windows,
                    members,
                    rows,
                    values,
                    by,
                    names,
                    aggs,
                    read,
                    placed,
                    only,
                    groups,
                    n,
                    out[n],
                );
            }
        }
        let first = firsts(groups);
        assert(rows_fit(ctx, windows, members, many, rows, values));
        assert(one_each(ctx, names, aggs, aims, windows, members, rows, values, out, first)) by {
            assert forall|n: int| 0 <= n < out.len() implies 0 <= #[trigger] first[n] < rows.len()
                && first[n] == groups[n].rows[0] by {
                reveal(is_grouped);
                assert(groups[n].rows.contains(groups[n].rows[0]));
            }
            assert forall|n: int| 0 <= n < out.len() implies if keyed_in(
                ctx,
                windows,
                members,
                first[n],
            ) {
                shows_keyed(
                    ctx,
                    names,
                    aggs,
                    aims,
                    pages(ctx, windows, members, windows[first[n]]),
                    key_at(ctx, windows, members, first[n]),
                    #[trigger] out[n],
                )
            } else {
                is_odd(ctx, names, windows, members, rows, values, out[n])
            } by {
                let i = first[n];
                assert(i == groups[n].rows[0]);
                let all = pages(ctx, windows, members, windows[i]);
                assert(groups_shown(ctx, names, aggs, aims, all, out));
                if !keyed_in(ctx, windows, members, i) {
                    lemma_is_odd(
                        ctx,
                        w,
                        windows,
                        members,
                        rows,
                        values,
                        by,
                        names,
                        aggs,
                        read,
                        placed,
                        only,
                        groups,
                        n,
                        out[n],
                    );
                }
            }
            assert forall|n: int, m: int|
                0 <= n < m < out.len() && keyed_in(ctx, windows, members, #[trigger] first[n])
                    && keyed_in(
                    ctx,
                    windows,
                    members,
                    #[trigger] first[m],
                ) implies windows[first[n]] != windows[first[m]] || key_at(
                ctx,
                windows,
                members,
                first[n],
            ) != key_at(ctx, windows, members, first[m]) by {
                reveal(rows_fit);
                lemma_first_apart(ctx, windows, members, many, rows, values, by, groups, n, m);
            }
            assert forall|span: Option<Span>| #[trigger]
                have_rows(
                    ctx,
                    windows,
                    members,
                    span,
                    first,
                    pages(ctx, windows, members, span),
                ) by {
                assert(groups_shown(
                    ctx,
                    names,
                    aggs,
                    aims,
                    pages(ctx, windows, members, span),
                    out,
                ));
            }
        }
        assert(first.len() == out.len());
    }
}

} // verus!
