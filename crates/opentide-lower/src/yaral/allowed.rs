//! The rows that are found for the groups of a query are rows that the written meaning allows.
//!
//! `yaral::entire` gives the groups of a query but for the order of the events in each and of the
//! groups among them (`entire::are_groups_of`). The meaning takes both in the order of its source
//! rows, of which it says that no page gives it: what it allows of a result is in any order
//! (`is_in_order`). What is proved ([`lemma_groups_allowed`]): where what a group shows does not
//! depend on which of its events stands first ([`first_is_free`]), the groups for which
//! `condition` is met show rows that the meaning finds (`after::is_found`), and that `after::gives`
//! allows, which is what `after::rule_gives` says of a rule ([`found_gives`]).
//!
//! [`lemma_rows_allowed`] says it of the rows of a plan: the groups whose values its columns have are
//! the groups that the meaning shows ([`rows_allowed`]), and what such a group shows for an outcome
//! variable is the value that the column is held to ([`lemma_shows_asked`]).
//! [`lemma_events_allowed`] says it of a query that does not group, where the ids of the events
//! tell its detections apart ([`ids_apart`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::algebra::seqs::lemma_filter_permuted;
use opentide_semantics::env::{Scope, Table, is_order};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::those;
use opentide_semantics::meaning::World;
use opentide_semantics::text::starts;
use opentide_semantics::value::{Key, Record, Text, Value, value_at, with};
use opentide_yaral::reading::{Kind, Line, Part, Query};
use vstd::prelude::*;

use super::entire::{are_groups_in, are_groups_of, are_rows_of, orders};
use super::found_groups::{are_kept, found_by, rows_ended};
use super::group_row::in_turn;
use super::grouped::{has_group, lemma_joins_group, lemma_new_group};
use super::kept_once::{ids_by, is_once, those_met};
use super::lines::{assigned, is_bare};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{
    Found, Shown, end_shown, found_of, gives, group_asked, is_found, is_in_order, is_kept, kept_of,
    match_columns, one_of_each, outcome_columns, shown, sorts,
};
use super::meaning::stages::conditions::condition_met;
use super::meaning::stages::events::{Ctx as Pages, Member, joined};
use super::meaning::stages::groups::{
    Group, GroupKey, Span, grouped, groups_in, groups_of, has_pivot, keeps, key_of, spans,
    spans_of, window_of,
};
use super::meaning::stages::outcomes::{
    aggregates, assign_all, assignment, calls_of, is_aggregate, is_called_at, is_total, totals_fit,
};
use super::meaning::stages::reads::{match_by, once, parts_of};
use super::page::rows_fit;
use super::plans::ends_there;
use super::rule_asked::said;
use super::shown::{part_in, totals_allowed};
use super::whole::are_events_of;
use super::{Ctx, Lowering};

verus! {

// ---- Some things and those that are kept of them
/// Where each thing stands that a filter leaves.
pub(super) proof fn lemma_kept_places<A>(s: Seq<A>, p: spec_fn(A) -> bool) -> (at: Seq<int>)
    ensures
        at.len() == s.filter(p).len(),
        forall|i: int|
            0 <= i < at.len() ==> 0 <= #[trigger] at[i] < s.len() && p(s[at[i]]) && s.filter(p)[i]
                == s[at[i]],
        forall|i: int, j: int| 0 <= i < j < at.len() ==> #[trigger] at[i] != #[trigger] at[j],
        forall|k: int| 0 <= k < s.len() && p(#[trigger] s[k]) ==> at.contains(k),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() == 0 {
        Seq::empty()
    } else {
        let less = s.drop_last();
        let before = lemma_kept_places(less, p);
        let n = s.len() - 1;
        let at = if p(s[n]) {
            before.push(n)
        } else {
            before
        };
        assert forall|i: int| 0 <= i < at.len() implies 0 <= #[trigger] at[i] < s.len() && p(
            s[at[i]],
        ) && s.filter(p)[i] == s[at[i]] by {
            if i < before.len() {
                assert(before[i] == at[i]);
                assert(less[before[i]] == s[before[i]]);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < at.len() implies #[trigger] at[i]
            != #[trigger] at[j] by {
            assert(before[i] == at[i]);
            if j < before.len() {
                assert(before[j] == at[j]);
            }
        }
        assert forall|k: int| 0 <= k < s.len() && p(#[trigger] s[k]) implies at.contains(k) by {
            if k < n {
                assert(less[k] == s[k]);
                let i = choose|i: int| 0 <= i < before.len() && before[i] == k;
                assert(at[i] == k);
            } else {
                assert(at[at.len() - 1] == k);
            }
        }
        at
    }
}

/// Whether one thing has another where it is, by the places `to`.
spec fn stands_for<A, B>(xs: Seq<A>, ys: Seq<B>, to: Seq<int>, a: A, b: B) -> bool {
    exists|k: int| 0 <= k < xs.len() && #[trigger] xs[k] == a && ys[to[k]] == b
}

/// Where each of some things has one of others that is kept where it is, those that are kept of
/// both are as many, and stand for each other.
proof fn lemma_kept_order<A, B>(
    xs: Seq<A>,
    ys: Seq<B>,
    to: Seq<int>,
    p: spec_fn(A) -> bool,
    q: spec_fn(B) -> bool,
) -> (at: Seq<int>)
    requires
        xs.len() == ys.len(),
        is_order(to, xs.len()),
        forall|i: int| 0 <= i < xs.len() ==> p(#[trigger] xs[i]) == q(ys[to[i]]),
    ensures
        xs.filter(p).len() == ys.filter(q).len(),
        is_order(at, ys.filter(q).len()),
        forall|i: int|
            0 <= i < at.len() ==> stands_for(
                xs,
                ys,
                to,
                xs.filter(p)[i],
                ys.filter(q)[#[trigger] at[i]],
            ),
{
    let here = lemma_kept_places(xs, p);
    let there = lemma_kept_places(ys, q);
    let n = xs.len();
    assert(to.no_duplicates());
    assert(here.no_duplicates());
    assert(there.no_duplicates());
    let gone = here.map_values(|k: int| to[k]);
    assert(gone.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < gone.len() && 0 <= j < gone.len() && i != j implies gone[i] != gone[j] by {
            assert(here[i] != here[j]);
            assert(to[here[i]] != to[here[j]]);
        }
    }
    // Every place of the others is one that `to` has.
    let all = Seq::new(n, |i: int| i);
    assert(to.to_set() =~= all.to_set()) by {
        assert(all.no_duplicates());
        to.unique_seq_to_set();
        all.unique_seq_to_set();
        assert forall|k: int| to.to_set().contains(k) implies all.to_set().contains(k) by {
            let i = choose|i: int| 0 <= i < to.len() && to[i] == k;
            assert(all[to[i]] == k);
        }
        vstd::set_lib::lemma_subset_equality(to.to_set(), all.to_set());
    }
    assert(gone.to_set() =~= there.to_set()) by {
        assert forall|k: int| gone.to_set().contains(k) implies there.to_set().contains(k) by {
            let i = choose|i: int| 0 <= i < gone.len() && gone[i] == k;
            assert(p(xs[here[i]]));
            assert(q(ys[to[here[i]]]));
        }
        assert forall|k: int| there.to_set().contains(k) implies gone.to_set().contains(k) by {
            let i = choose|i: int| 0 <= i < there.len() && there[i] == k;
            assert(q(ys[there[i]]));
            assert(all[k] == k);
            assert(all.to_set().contains(k));
            assert(to.to_set().contains(k));
            let m = choose|m: int| 0 <= m < to.len() && to[m] == k;
            assert(p(xs[m]));
            let h = choose|h: int| 0 <= h < here.len() && here[h] == m;
            assert(gone[h] == k);
        }
    }
    gone.unique_seq_to_set();
    there.unique_seq_to_set();
    let at = Seq::new(here.len(), |i: int| there.index_of(gone[i]));
    assert forall|i: int| 0 <= i < at.len() implies 0 <= #[trigger] at[i] < there.len()
        && there[at[i]] == gone[i] by {
        assert(gone.to_set().contains(gone[i]));
        assert(there.contains(gone[i]));
    }
    assert forall|i: int, j: int| 0 <= i < j < at.len() implies #[trigger] at[i]
        != #[trigger] at[j] by {
        assert(there[at[i]] == gone[i] && there[at[j]] == gone[j]);
        assert(gone[i] != gone[j]);
    }
    assert forall|i: int| 0 <= i < at.len() implies stands_for(
        xs,
        ys,
        to,
        xs.filter(p)[i],
        ys.filter(q)[#[trigger] at[i]],
    ) by {
        let k = here[i];
        assert(xs[k] == xs.filter(p)[i]);
        assert(there[at[i]] == gone[i]);
        assert(ys.filter(q)[at[i]] == ys[there[at[i]]]);
    }
    at
}

// ---- The groups of the same events in another order
/// Whether two groups are of the same key and the same events, in whatever order.
pub(super) open spec fn alike(a: Group, b: Group) -> bool {
    a.key == b.key && a.members.to_multiset() == b.members.to_multiset()
}

/// Whether an event is of a key.
spec fn of_key(ctx: Pages, span: Option<Span>, key: GroupKey) -> spec_fn(Member) -> bool {
    |m: Member| key_of(ctx, span, m) matches Some(k) && k.0 == key
}

/// Whether some groups are those of the keys of some events.
spec fn by_key(ctx: Pages, span: Option<Span>, members: Seq<Member>, groups: Seq<Group>) -> bool {
    &&& forall|h: int|
        0 <= h < groups.len() ==> (#[trigger] groups[h]).members == members.filter(
            of_key(ctx, span, groups[h].key),
        ) && groups[h].members.len() > 0 && groups[h].key.span == span
    &&& forall|h: int, j: int|
        0 <= h < j < groups.len() ==> (#[trigger] groups[h]).key != (#[trigger] groups[j]).key
    &&& forall|i: int|
        0 <= i < members.len() ==> ((#[trigger] key_of(ctx, span, members[i])) matches Some(k)
            ==> has_group(groups, k.0))
}

/// The groups that the meaning makes are those of the keys.
#[verifier::spinoff_prover]
proof fn lemma_by_key(ctx: Pages, span: Option<Span>, members: Seq<Member>)
    ensures
        by_key(ctx, span, members, grouped(ctx, span, members)),
    decreases members.len(),
{
    hide(key_of);
    reveal(Seq::filter);
    if members.len() > 0 {
        let less = members.drop_last();
        let m = members.last();
        lemma_by_key(ctx, span, less);
        let before = grouped(ctx, span, less);
        let now = grouped(ctx, span, members);
        let found = key_of(ctx, span, m);
        if let Some((key, values)) = found {
            assert(key.span == span) by {
                reveal(key_of);
            }
            if has_group(before, key) {
                let h = choose|h: int| 0 <= h < before.len() && (#[trigger] before[h]).key == key;
                lemma_joins_group(before, key, values, m, h);
                assert forall|j: int| 0 <= j < now.len() implies (#[trigger] now[j]).members
                    == members.filter(of_key(ctx, span, now[j].key)) && now[j].members.len() > 0
                    && now[j].key.span == span && now[j].key == before[j].key by {
                    assert(before[j].members == less.filter(of_key(ctx, span, before[j].key)));
                }
            } else {
                lemma_new_group(before, key, values, m);
                assert(less.filter(of_key(ctx, span, key)).len() == 0) by {
                    let kept = less.filter(of_key(ctx, span, key));
                    let at = lemma_kept_places(less, of_key(ctx, span, key));
                    if kept.len() > 0 {
                        assert(of_key(ctx, span, key)(less[at[0]]));
                        assert(has_group(before, key));
                    }
                }
                assert forall|j: int| 0 <= j < now.len() implies (#[trigger] now[j]).members
                    == members.filter(of_key(ctx, span, now[j].key)) && now[j].members.len() > 0
                    && now[j].key.span == span by {
                    if j == 0 {
                        assert(now[0].members =~= members.filter(of_key(ctx, span, key)));
                    } else {
                        assert(now[j] == before[j - 1]);
                    }
                }
                assert forall|a: int, b: int| 0 <= a < b < now.len() implies (#[trigger] now[a]).key
                    != (#[trigger] now[b]).key by {
                    assert(now[b] == before[b - 1]);
                    if a > 0 {
                        assert(now[a] == before[a - 1]);
                    }
                }
            }
            assert forall|k: GroupKey| has_group(before, k) || k == key implies has_group(
                now,
                k,
            ) by {
                if has_group(before, k) {
                    let h = choose|h: int| 0 <= h < before.len() && (#[trigger] before[h]).key == k;
                    if has_group(before, key) {
                        assert(now[h].key == k);
                    } else {
                        assert(now[h + 1].key == k);
                    }
                } else {
                    assert(now[0].key == k);
                }
            }
        } else {
            assert forall|j: int| 0 <= j < now.len() implies (#[trigger] now[j]).members
                == members.filter(of_key(ctx, span, now[j].key)) by {
                assert(before[j].members == less.filter(of_key(ctx, span, before[j].key)));
            }
        }
        assert forall|i: int| 0 <= i < members.len() implies ((#[trigger] key_of(
            ctx,
            span,
            members[i],
        )) matches Some(k) ==> has_group(now, k.0)) by {
            if i < less.len() {
                assert(less[i] == members[i]);
            }
        }
    }
}

/// Each group of some events is alike one of the same events in another order.
proof fn lemma_alike(ctx: Pages, span: Option<Span>, a: Seq<Member>, b: Seq<Member>, h: int) -> (k:
    int)
    requires
        a.to_multiset() == b.to_multiset(),
        0 <= h < grouped(ctx, span, a).len(),
    ensures
        0 <= k < grouped(ctx, span, b).len(),
        alike(grouped(ctx, span, a)[h], grouped(ctx, span, b)[k]),
{
    lemma_by_key(ctx, span, a);
    lemma_by_key(ctx, span, b);
    let (ga, gb) = (grouped(ctx, span, a), grouped(ctx, span, b));
    let key = ga[h].key;
    let p = of_key(ctx, span, key);
    lemma_filter_permuted(a, b, p);
    a.filter(p).to_multiset_ensures();
    b.filter(p).to_multiset_ensures();
    assert(b.filter(p).len() == a.filter(p).len());
    let at = lemma_kept_places(b, p);
    assert(p(b[at[0]]));
    assert(key_of(ctx, span, b[at[0]]) is Some);
    assert(has_group(gb, key));
    let k = choose|k: int| 0 <= k < gb.len() && (#[trigger] gb[k]).key == key;
    k
}

/// Each window of a query is one.
proof fn lemma_once_each_one<T>(xs: Seq<T>)
    ensures
        once(xs).no_duplicates(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        lemma_once_each_one(xs.drop_last());
    }
}

/// The windows of a query with blocks or hops differ.
proof fn lemma_spans_apart(ctx: Pages)
    requires
        window_of(ctx.query) matches Some(w) ==> w.kind is Tumbling || w.kind is Hop
            && w.seconds is Some,
    ensures
        spans(ctx).no_duplicates(),
{
    assert forall|xs: Seq<Span>| (#[trigger] once(xs)).no_duplicates() by {
        lemma_once_each_one(xs);
    }
    if let Some(w) = window_of(ctx.query) {
        let all = spans_of(ctx, w);
        assert(all.no_duplicates());
        assert forall|i: int, j: int|
            0 <= i < spans(ctx).len() && 0 <= j < spans(ctx).len() && i != j implies spans(ctx)[i]
            != spans(ctx)[j] by {
            assert(all[i] != all[j]);
        }
    }
}

/// Whether one of some lists has a group.
spec fn lists_have(of: Seq<Seq<Group>>, g: Group) -> bool {
    exists|s: int, k: int| 0 <= s < of.len() && 0 <= k < of[s].len() && #[trigger] of[s][k] == g
}

/// Lists one after another that have no key in common and none twice have none twice.
proof fn lemma_keys_apart(of: Seq<Seq<Group>>, at: Seq<Option<Span>>)
    requires
        of.len() == at.len(),
        at.no_duplicates(),
        forall|s: int, h: int|
            0 <= s < of.len() && 0 <= h < of[s].len() ==> (#[trigger] of[s][h]).key.span == at[s],
        forall|s: int, h: int, j: int|
            0 <= s < of.len() && 0 <= h < j < of[s].len() ==> (#[trigger] of[s][h]).key != (
            #[trigger] of[s][j]).key,
    ensures
        forall|h: int, j: int|
            0 <= h < j < of.flatten().len() ==> (#[trigger] of.flatten()[h]).key != (
            #[trigger] of.flatten()[j]).key,
        forall|h: int| 0 <= h < of.flatten().len() ==> lists_have(of, #[trigger] of.flatten()[h]),
        forall|s: int, k: int|
            0 <= s < of.len() && 0 <= k < of[s].len() ==> of.flatten().contains(
                #[trigger] of[s][k],
            ),
    decreases of.len(),
{
    if of.len() > 0 {
        let (rest, later) = (of.drop_first(), at.drop_first());
        assert forall|s: int, h: int| 0 <= s < rest.len() && 0 <= h < rest[s].len() implies (
        #[trigger] rest[s][h]).key.span == later[s] by {
            assert(rest[s] == of[s + 1]);
            assert(of[s + 1][h].key.span == at[s + 1]);
        }
        assert forall|s: int, h: int, j: int|
            0 <= s < rest.len() && 0 <= h < j < rest[s].len() implies (#[trigger] rest[s][h]).key
            != (#[trigger] rest[s][j]).key by {
            assert(of[s + 1][h].key != of[s + 1][j].key);
        }
        lemma_keys_apart(rest, later);
        let (first, more, all) = (of[0], rest.flatten(), of.flatten());
        assert(all == first + more);
        assert forall|h: int| 0 <= h < more.len() implies (#[trigger] more[h]).key.span
            != at[0] by {
            assert(lists_have(rest, more[h]));
            let (s, k) = choose|s: int, k: int|
                0 <= s < rest.len() && 0 <= k < rest[s].len() && #[trigger] rest[s][k] == more[h];
            assert(rest[s][k].key.span == later[s]);
            assert(later[s] == at[s + 1]);
        }
        assert forall|h: int, j: int| 0 <= h < j < all.len() implies (#[trigger] all[h]).key != (
        #[trigger] all[j]).key by {
            if j < first.len() {
                assert(of[0][h].key != of[0][j].key);
            } else if h < first.len() {
                assert(of[0][h].key.span == at[0]);
                assert(all[j] == more[j - first.len()]);
            } else {
                assert(all[h] == more[h - first.len()] && all[j] == more[j - first.len()]);
            }
        }
        assert forall|h: int| 0 <= h < all.len() implies lists_have(of, #[trigger] all[h]) by {
            if h < first.len() {
                assert(of[0][h] == all[h]);
            } else {
                assert(lists_have(rest, more[h - first.len()]));
                let (s, k) = choose|s: int, k: int|
                    0 <= s < rest.len() && 0 <= k < rest[s].len() && #[trigger] rest[s][k] == more[h
                        - first.len()];
                assert(of[s + 1][k] == all[h]);
            }
        }
        assert forall|s: int, k: int|
            0 <= s < of.len() && 0 <= k < of[s].len() implies all.contains(#[trigger] of[s][k]) by {
            if s == 0 {
                assert(all[k] == of[0][k]);
            } else {
                assert(rest[s - 1][k] == of[s][k]);
                let h = choose|h: int| 0 <= h < more.len() && more[h] == rest[s - 1][k];
                assert(all[first.len() + h] == of[s][k]);
            }
        }
    }
}

/// Whether rows are what the query shows of rows that the meaning finds (`after::is_found`). It is
/// what `after::gives` says of a query whose rows are not the vendor's alone (`after::is_vendors`),
/// and so what `after::rule_gives` says of a rule.
pub(super) open spec fn found_gives(ctx: Pages, rows: Seq<Shown>) -> bool {
    &&& gives(ctx, rows)
    &&& exists|found: Seq<Found>| #[trigger]
        is_found(ctx, found) && rows == found.map_values(|f: Found| shown(ctx, f))
}

/// Whether a query is a rule without a window before or after an event.
pub(super) open spec fn plain_rule(ctx: Pages) -> bool {
    &&& !ctx.base.search
    &&& window_of(ctx.query) matches Some(w) ==> w.kind is Tumbling || w.kind is Hop
        && w.seconds is Some
    &&& ends_there(ctx.query)
}

/// The groups of a query are those that the meaning has, each alike one of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_groups_order(ctx: Pages, groups: Seq<Group>) -> (to: Seq<int>)
    requires
        plain_rule(ctx),
        are_groups_of(ctx, groups),
    ensures
        groups_of(ctx).len() == groups.len(),
        is_order(to, groups.len()),
        forall|n: int| 0 <= n < groups.len() ==> alike(#[trigger] groups[n], groups_of(ctx)[to[n]]),
{
    hide(joined);
    hide(keeps);
    hide(spans);
    hide(grouped);
    hide(key_of);
    let of = choose|of: spec_fn(Option<Span>) -> Seq<Member>| #[trigger]
        orders(ctx, of) && are_groups_in(ctx, of, groups);
    let all = spans(ctx);
    let meant = |s: Option<Span>| joined(ctx, keeps(ctx, s));
    let lists = all.map_values(|s: Option<Span>| groups_in(ctx, s));
    let whole = groups_of(ctx);
    assert(whole == lists.flatten());
    lemma_spans_apart(ctx);
    assert forall|s: Option<Span>| #[trigger] groups_in(ctx, s) == grouped(ctx, s, meant(s)) by {
        let made = grouped(ctx, s, meant(s));
        made.lemma_filter_len(|g: Group| has_pivot(ctx, g));
        lemma_all_kept(made, |g: Group| has_pivot(ctx, g));
    }
    assert forall|s: Option<Span>| by_key(ctx, s, meant(s), #[trigger] groups_in(ctx, s)) by {
        lemma_by_key(ctx, s, meant(s));
    }
    lemma_keys_apart(lists, all);
    let to = Seq::new(
        groups.len(),
        |n: int| choose|k: int| 0 <= k < whole.len() && alike(groups[n], #[trigger] whole[k]),
    );
    assert forall|n: int| 0 <= n < groups.len() implies 0 <= to[n] < whole.len() && alike(
        #[trigger] groups[n],
        whole[to[n]],
    ) by {
        let s = choose|s: Option<Span>| #[trigger]
            all.contains(s) && grouped(ctx, s, of(s)).contains(groups[n]);
        let i = choose|i: int| 0 <= i < all.len() && all[i] == s;
        let here = grouped(ctx, s, of(s));
        let h = choose|h: int| 0 <= h < here.len() && here[h] == groups[n];
        let k = lemma_alike(ctx, s, of(s), meant(s), h);
        assert(groups_in(ctx, s) == grouped(ctx, s, meant(s)));
        assert(lists[i][k] == grouped(ctx, s, meant(s))[k]);
        let j = choose|j: int| 0 <= j < whole.len() && whole[j] == lists[i][k];
        assert(alike(groups[n], whole[j]));
    }
    let back = Seq::new(
        whole.len(),
        |k: int| choose|n: int| 0 <= n < groups.len() && alike(#[trigger] groups[n], whole[k]),
    );
    assert forall|k: int| 0 <= k < whole.len() implies 0 <= #[trigger] back[k] < groups.len()
        && alike(groups[back[k]], whole[k]) by {
        assert(lists_have(lists, whole[k]));
        let (i, h) = choose|i: int, h: int|
            0 <= i < lists.len() && 0 <= h < lists[i].len() && #[trigger] lists[i][h] == whole[k];
        let s = all[i];
        assert(all.contains(s));
        assert(groups_in(ctx, s) == grouped(ctx, s, meant(s)));
        let m = lemma_alike(ctx, s, meant(s), of(s), h);
        assert(groups.contains(grouped(ctx, s, of(s))[m]));
        let n = choose|n: int| 0 <= n < groups.len() && groups[n] == grouped(ctx, s, of(s))[m];
        assert(alike(groups[n], whole[k]));
    }
    let (mine, theirs) = (groups.map_values(|g: Group| g.key), whole.map_values(|g: Group| g.key));
    assert(mine.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < mine.len() && 0 <= j < mine.len() && i != j implies mine[i] != mine[j] by {
            assert(groups[i].key != groups[j].key);
        }
    }
    assert(theirs.no_duplicates()) by {
        assert forall|i: int, j: int|
            0 <= i < theirs.len() && 0 <= j < theirs.len() && i != j implies theirs[i]
            != theirs[j] by {
            assert(whole[i].key != whole[j].key);
        }
    }
    assert(mine.to_set() =~= theirs.to_set()) by {
        assert forall|k: GroupKey| mine.to_set().contains(k) implies theirs.to_set().contains(
            k,
        ) by {
            let n = choose|n: int| 0 <= n < mine.len() && mine[n] == k;
            assert(alike(groups[n], whole[to[n]]));
            assert(theirs[to[n]] == k);
        }
        assert forall|k: GroupKey| theirs.to_set().contains(k) implies mine.to_set().contains(
            k,
        ) by {
            let n = choose|n: int| 0 <= n < theirs.len() && theirs[n] == k;
            assert(0 <= back[n] < groups.len());
            assert(mine[back[n]] == k);
        }
    }
    mine.unique_seq_to_set();
    theirs.unique_seq_to_set();
    assert forall|i: int, j: int| 0 <= i < j < to.len() implies #[trigger] to[i]
        != #[trigger] to[j] by {
        assert(alike(groups[i], whole[to[i]]));
        assert(alike(groups[j], whole[to[j]]));
        assert(groups[i].key != groups[j].key);
    }
    to
}

/// All is left where all is to be.
proof fn lemma_all_kept<A>(s: Seq<A>, p: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < s.len() ==> p(#[trigger] s[i]),
    ensures
        s.filter(p) == s,
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let less = s.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies p(#[trigger] less[i]) by {
            assert(less[i] == s[i]);
        }
        lemma_all_kept(less, p);
        assert(p(s[s.len() - 1]));
    }
    assert(s.filter(p) =~= s);
}

// ---- What the groups show
/// Whether a group is one of a query, its events in some order.
pub(super) open spec fn is_group_of(ctx: Pages, g: Group) -> bool {
    exists|of: spec_fn(Option<Span>) -> Seq<Member>, span: Option<Span>|
        #![trigger orders(ctx, of), spans(ctx).contains(span)]
        orders(ctx, of) && spans(ctx).contains(span) && grouped(ctx, span, of(span)).contains(g)
}

/// Whether it is free which event of a group of the query stands first: the same aggregates fit
/// it, it shows the same, and meets `condition` alike. The parts of a query with `match` that stand
/// outside an aggregate read the things of `match` alone, so this is a premise about those that
/// read an event (`outcome: $h = $e1.principal.hostname`, which the vendor refuses) and about two
/// values of one key (1 and 1.0), of which the meaning shows the first.
pub(super) open spec fn first_is_free(ctx: Pages) -> bool {
    forall|a: Group, b: Group, totals: Map<ByteSpan, Value>|
        #![trigger found_of(ctx, a, totals), found_of(ctx, b, totals)]
        is_group_of(ctx, a) && is_group_of(ctx, b) && alike(a, b) && totals_fit(
            ctx,
            a.members,
            totals,
        ) ==> {
            &&& totals_fit(ctx, b.members, totals)
            &&& shown(ctx, found_of(ctx, a, totals)) == shown(ctx, found_of(ctx, b, totals))
            &&& condition_met(found_of(ctx, a, totals).asked, ctx.query.condition@)
                == condition_met(found_of(ctx, b, totals).asked, ctx.query.condition@)
        }
}

/// The groups that the meaning makes and those in another order are groups of the query.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_are_of(ctx: Pages, groups: Seq<Group>)
    requires
        plain_rule(ctx),
        are_groups_of(ctx, groups),
    ensures
        forall|n: int| 0 <= n < groups.len() ==> is_group_of(ctx, #[trigger] groups[n]),
        forall|k: int|
            0 <= k < groups_of(ctx).len() ==> is_group_of(ctx, #[trigger] groups_of(ctx)[k]),
{
    hide(joined);
    hide(keeps);
    hide(spans);
    hide(grouped);
    hide(key_of);
    let of = choose|of: spec_fn(Option<Span>) -> Seq<Member>| #[trigger]
        orders(ctx, of) && are_groups_in(ctx, of, groups);
    assert forall|n: int| 0 <= n < groups.len() implies is_group_of(ctx, #[trigger] groups[n]) by {
        let s = choose|s: Option<Span>| #[trigger]
            spans(ctx).contains(s) && grouped(ctx, s, of(s)).contains(groups[n]);
        assert(orders(ctx, of) && spans(ctx).contains(s));
    }
    let meant = |s: Option<Span>| joined(ctx, keeps(ctx, s));
    assert(orders(ctx, meant));
    let lists = spans(ctx).map_values(|s: Option<Span>| groups_in(ctx, s));
    lemma_listed(lists);
    assert forall|k: int| 0 <= k < groups_of(ctx).len() implies is_group_of(
        ctx,
        #[trigger] groups_of(ctx)[k],
    ) by {
        let g = groups_of(ctx)[k];
        assert(lists_have(lists, lists.flatten()[k]));
        let (i, h) = choose|i: int, h: int|
            0 <= i < lists.len() && 0 <= h < lists[i].len() && #[trigger] lists[i][h] == g;
        let s = spans(ctx)[i];
        let made = grouped(ctx, s, meant(s));
        let at = lemma_kept_places(made, |g: Group| has_pivot(ctx, g));
        assert(made[at[h]] == g);
        assert(spans(ctx).contains(s));
    }
}

/// Each of some lists one after another is of one of them.
proof fn lemma_listed(of: Seq<Seq<Group>>)
    ensures
        forall|h: int| 0 <= h < of.flatten().len() ==> lists_have(of, #[trigger] of.flatten()[h]),
    decreases of.len(),
{
    if of.len() > 0 {
        let rest = of.drop_first();
        lemma_listed(rest);
        assert(of.flatten() == of[0] + rest.flatten());
        assert forall|h: int| 0 <= h < of.flatten().len() implies lists_have(
            of,
            #[trigger] of.flatten()[h],
        ) by {
            if h < of[0].len() {
                assert(of[0][h] == of.flatten()[h]);
            } else {
                let g = rest.flatten()[h - of[0].len()];
                assert(lists_have(rest, g));
                let (s, k) = choose|s: int, k: int|
                    0 <= s < rest.len() && 0 <= k < rest[s].len() && #[trigger] rest[s][k] == g;
                assert(of[s + 1][k] == of.flatten()[h]);
            }
        }
    }
}

/// The groups for which `condition` is met show rows that the meaning allows.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub(super) proof fn lemma_groups_allowed(
    ctx: Pages,
    groups: Seq<Group>,
    totals: Seq<Map<ByteSpan, Value>>,
)
    requires
        plain_rule(ctx),
        first_is_free(ctx),
        are_groups_of(ctx, groups),
        totals.len() == groups.len(),
        forall|n: int|
            0 <= n < groups.len() ==> totals_fit(ctx, (#[trigger] groups[n]).members, totals[n]),
    ensures
        found_gives(
            ctx,
            found_by(ctx, groups, totals).filter(
                |f: Found| condition_met(f.asked, ctx.query.condition@),
            ).map_values(|f: Found| shown(ctx, f)),
        ),
{
    hide(groups_of);
    hide(totals_fit);
    hide(found_of);
    hide(shown);
    hide(condition_met);
    hide(is_group_of);
    lemma_are_of(ctx, groups);
    let to = lemma_groups_order(ctx, groups);
    let whole = groups_of(ctx);
    let met = |f: Found| condition_met(f.asked, ctx.query.condition@);
    let by = |key: GroupKey|
        totals[choose|n: int| 0 <= n < groups.len() && (#[trigger] groups[n]).key == key];
    assert forall|n: int| 0 <= n < groups.len() implies by((#[trigger] groups[n]).key)
        == totals[n] by {
        let k = choose|k: int| 0 <= k < groups.len() && (#[trigger] groups[k]).key == groups[n].key;
        let of = choose|of: spec_fn(Option<Span>) -> Seq<Member>| #[trigger]
            orders(ctx, of) && are_groups_in(ctx, of, groups);
        if k < n {
            assert(groups[k].key != groups[n].key);
        } else if n < k {
            assert(groups[n].key != groups[k].key);
        }
    }
    let none = Seq::<Group>::empty();
    let all = whole + none;
    assert(all =~= whole);
    let mine = found_by(ctx, groups, totals);
    let theirs = all.map_values(|g: Group| found_of(ctx, g, by(g.key)));
    assert(to.len() == groups.len());
    // Every group of the meaning is one of these.
    assert forall|k: int| 0 <= k < all.len() implies totals_fit(
        ctx,
        (#[trigger] all[k]).members,
        by(all[k].key),
    ) by {
        let n = lemma_order_has(to, groups.len(), k);
        let (a, b) = (groups[n], whole[k]);
        assert(alike(a, b));
        assert(totals_fit(ctx, a.members, totals[n]));
        let (x, y) = (found_of(ctx, a, totals[n]), found_of(ctx, b, totals[n]));
    }
    assert forall|n: int| 0 <= n < groups.len() implies met(#[trigger] mine[n]) == met(
        theirs[to[n]],
    ) && shown(ctx, mine[n]) == shown(ctx, theirs[to[n]]) by {
        let (a, b) = (groups[n], whole[to[n]]);
        assert(alike(a, b));
        assert(by(b.key) == totals[n]);
        assert(mine[n] == found_of(ctx, a, totals[n]));
        assert(theirs[to[n]] == found_of(ctx, b, totals[n]));
    }
    let at = lemma_kept_order(mine, theirs, to, met, met);
    let kept = kept_of(ctx, none, by);
    assert(kept == theirs.filter(met));
    assert(is_kept(ctx, kept)) by {
        assert(none.map_values(|g: Group| g.key).no_duplicates());
    }
    let found = at.map_values(|i: int| kept[i]);
    assert(is_found(ctx, found)) by {
        lemma_nothing_after(ctx, kept, at);
    }
    assert(mine.filter(met).map_values(|f: Found| shown(ctx, f)) =~= found.map_values(
        |f: Found| shown(ctx, f),
    )) by {
        assert forall|i: int| 0 <= i < at.len() implies shown(ctx, mine.filter(met)[i]) == shown(
            ctx,
            kept[#[trigger] at[i]],
        ) by {
            assert(stands_for(mine, theirs, to, mine.filter(met)[i], theirs.filter(met)[at[i]]));
            let k = choose|k: int|
                0 <= k < mine.len() && #[trigger] mine[k] == mine.filter(met)[i] && theirs[to[k]]
                    == theirs.filter(met)[at[i]];
            assert(shown(ctx, mine[k]) == shown(ctx, theirs[to[k]]));
        }
    }
}

/// An order has each place.
proof fn lemma_order_has(to: Seq<int>, n: nat, k: int) -> (i: int)
    requires
        is_order(to, n),
        0 <= k < n,
    ensures
        0 <= i < n,
        to[i] == k,
{
    let all = Seq::new(n, |i: int| i);
    assert(to.no_duplicates());
    assert(all.no_duplicates());
    to.unique_seq_to_set();
    all.unique_seq_to_set();
    assert forall|x: int| to.to_set().contains(x) implies all.to_set().contains(x) by {
        let i = choose|i: int| 0 <= i < to.len() && to[i] == x;
        assert(all[to[i]] == x);
    }
    vstd::set_lib::lemma_subset_equality(to.to_set(), all.to_set());
    assert(all[k] == k);
    assert(all.to_set().contains(k));
    assert(to.to_set().contains(k));
    choose|i: int| 0 <= i < to.len() && to[i] == k
}

/// A rule that says nothing behind its `condition` may give what that keeps in any order.
proof fn lemma_nothing_after(ctx: Pages, kept: Seq<Found>, at: Seq<int>)
    requires
        ends_there(ctx.query),
        is_kept(ctx, kept),
        is_order(at, kept.len()),
    ensures
        is_found(ctx, at.map_values(|i: int| kept[i])),
{
    let after = at.map_values(|i: int| kept[i]);
    assert(super::meaning::stages::after::listed_of(ctx.query.dedup@).len() == 0) by {
        assert(ctx.query.dedup@.map_values(|s: opentide_yaral::reading::Listed| s.of@)
            =~= Seq::empty());
    }
    assert(sorts(ctx.query).len() == 0) by {
        assert(ctx.query.order@.map_values(|s: opentide_yaral::reading::Sorted| s.by@)
            =~= Seq::empty());
    }
    assert(is_in_order(ctx, kept, after));
    assert(super::meaning::stages::after::is_deduped(ctx, kept, kept));
    assert(after == super::meaning::stages::after::limited(after, ctx.query.limit@));
}

// ---- The rows of a plan
/// Whether each aggregate of `outcome` is the whole of a line (`$n = count($e.metadata.id)`).
/// Where one stands in an expression (`$n = count($e.metadata.id) + 1`), nothing is said.
pub(super) open spec fn aggregates_alone(query: Query) -> bool {
    forall|i: int|
        0 <= i < calls_of(query).len() ==> exists|k: int|
            #![trigger query.outcome@[k]]
            0 <= k < query.outcome@.len() && (assigned(query.outcome@[k]) matches Some((_, of))
                && of.at == (#[trigger] calls_of(query)[i]).0 && of.is == Kind::Call(
                calls_of(query)[i].1,
            ) && is_bare(of))
}

/// The rows of the pages for some groups for which the condition is met.
pub(super) open spec fn met_by(
    ctx: Pages,
    groups: Seq<Group>,
    totals: Seq<Map<ByteSpan, Value>>,
) -> Seq<Found> {
    found_by(ctx, groups, totals).filter(|f: Found| condition_met(f.asked, ctx.query.condition@))
}

/// Whether some rows of a plan are rows that the meaning allows. There are groups of the query,
/// and values that the pages allow for their aggregates, of which the rows with the condition met
/// ([`met_by`]) are both: what the plan's columns have, row by row (`rows_fit`, which reads
/// `Found::asked`), and, as the query shows them (`Found::columns`), what the meaning gives. It is
/// one list of `found_of`, which makes the two of the same values: a row of a plan with `$n = 7`
/// where the pages count 5 is none of them. With a window in `match`, `window_start` and `window_end`
/// of each row are the ends of the window of its group (`found_groups::rows_ended`), where no line of
/// `outcome` has one of those names.
pub(super) open spec fn rows_allowed(
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>, totals: Seq<Map<ByteSpan, Value>>|
        {
            &&& #[trigger] are_met(ctx, groups, totals)
            &&& rows_fit(l, Ctx::Grouped, w, at, out, met_by(ctx, groups, totals))
            &&& found_gives(ctx, met_by(ctx, groups, totals).map_values(|f: Found| shown(ctx, f)))
            &&& rows_ended(ctx, out, met_by(ctx, groups, totals), groups, totals)
        }
}

/// Whether these are the groups of a query, with a value that the pages allow for each aggregate.
pub(super) open spec fn are_met(
    ctx: Pages,
    groups: Seq<Group>,
    totals: Seq<Map<ByteSpan, Value>>,
) -> bool {
    &&& are_groups_of(ctx, groups)
    &&& totals.len() == groups.len()
    &&& forall|n: int|
        0 <= n < groups.len() ==> totals_fit(ctx, (#[trigger] groups[n]).members, totals[n])
}

/// The columns of a row of the pages have for each outcome variable the value that the plan's
/// column is held to (`Found::asked`), so what is shown is what the plan gives ([`rows_allowed`]).
pub(super) proof fn lemma_shows_asked(ctx: Pages, g: Group, totals: Map<ByteSpan, Value>, k: int)
    requires
        0 <= k < ctx.query.outcome@.len(),
        assignment(ctx.query.outcome@[k]) matches Some((x, _)) && x != "window_start"@ && x
            != "window_end"@,
    ensures
        ({
            let (found, x) = (
                found_of(ctx, g, totals),
                assignment(ctx.query.outcome@[k])->Some_0.0,
            );
            value_at(found.columns, x) == found.asked.held[x]
        }),
{
    let lines = ctx.query.outcome@;
    let x = assignment(lines[k])->Some_0.0;
    let q = group_asked(ctx, g, totals);
    let held = assign_all(q, lines);
    let by = match_by(ctx.query);
    let row = match_columns(by, g.values, by.len());
    let grouped = outcome_columns(row, held, lines);
    lemma_all_held(q, lines, k);
    lemma_outcome_shown(row, held, lines, k);
    if let Some(s) = g.key.span {
        let first = with(grouped, "window_start"@, Value::Time(s.start));
        lemma_with(grouped, "window_start"@, Value::Time(s.start), x);
        lemma_with(first, "window_end"@, Value::Time(end_shown(ctx.base.env, s)), x);
    }
}

/// Each line that assigns a variable gives it a value.
proof fn lemma_all_held(q: Asked, lines: Seq<Line>, k: int)
    requires
        0 <= k < lines.len(),
        assignment(lines[k]) is Some,
    ensures
        assign_all(q, lines).contains_key(assignment(lines[k])->Some_0.0),
    decreases lines.len(),
{
    if k < lines.len() - 1 {
        assert(lines.drop_last()[k] == lines[k]);
        lemma_all_held(q, lines.drop_last(), k);
    }
}

/// The column of each of them has the value that the variable is left with.
proof fn lemma_outcome_shown(row: Record, held: Map<Text, Value>, lines: Seq<Line>, k: int)
    requires
        0 <= k < lines.len(),
        assignment(lines[k]) is Some,
        held.contains_key(assignment(lines[k])->Some_0.0),
    ensures
        value_at(outcome_columns(row, held, lines), assignment(lines[k])->Some_0.0)
            == held[assignment(lines[k])->Some_0.0],
    decreases lines.len(),
{
    let x = assignment(lines[k])->Some_0.0;
    let before = outcome_columns(row, held, lines.drop_last());
    if k < lines.len() - 1 {
        assert(lines.drop_last()[k] == lines[k]);
        lemma_outcome_shown(row, held, lines.drop_last(), k);
    }
    if let Some((y, _)) = assignment(lines.last()) {
        if held.contains_key(y) {
            lemma_with(before, y, held[y], x);
        }
    }
}

/// The expression of a line is among those of the lines.
pub(super) proof fn lemma_line_listed(lines: Seq<Line>, k: int)
    requires
        0 <= k < lines.len(),
        lines[k].says is Part,
    ensures
        parts_of(lines).contains(said(lines[k])),
    decreases lines.len(),
{
    let part = said(lines[k]);
    let before = parts_of(lines.drop_last());
    if k == lines.len() - 1 {
        assert(before.push(part)[before.len() as int] == part);
    } else {
        assert(lines.drop_last()[k] == lines[k]);
        lemma_line_listed(lines.drop_last(), k);
        let i = choose|i: int| 0 <= i < before.len() && before[i] == part;
        assert(parts_of(lines)[i] == part);
    }
}

/// What one of some lists has is in all of them, one after another.
proof fn lemma_in_all<T>(of: Seq<Seq<T>>, i: int, j: int)
    requires
        0 <= i < of.len(),
        0 <= j < of[i].len(),
    ensures
        of.flatten().contains(of[i][j]),
    decreases of.len(),
{
    let rest = of.drop_first();
    assert(of.flatten() == of[0] + rest.flatten());
    if i == 0 {
        assert(of.flatten()[j] == of[i][j]);
    } else {
        assert(rest[i - 1] == of[i]);
        lemma_in_all(rest, i - 1, j);
        let k = choose|k: int| 0 <= k < rest.flatten().len() && rest.flatten()[k] == of[i][j];
        assert(of.flatten()[of[0].len() + k] == of[i][j]);
    }
}

/// What the lowering takes for an aggregate is one of the pages.
proof fn lemma_is_aggregate(name: Text)
    requires
        super::kinds::is_aggregate(name),
    ensures
        is_aggregate(name),
{
    reveal_strlit("window.");
    let of = seq![
        "window.first"@,
        "window.last"@,
        "window.avg"@,
        "window.median"@,
        "window.range"@,
        "window.stddev"@,
        "window.variance"@,
    ];
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    reveal_strlit("window.avg");
    reveal_strlit("window.median");
    reveal_strlit("window.range");
    reveal_strlit("window.stddev");
    reveal_strlit("window.variance");
    assert forall|k: int| 0 <= k < 7 implies starts(#[trigger] of[k], "window."@) by {
        assert(of[k].take(7) =~= "window."@);
    }
    if !is_aggregate(name) {
        assert(exists|k: int| 0 <= k < 7 && #[trigger] of[k] == name) by {
            assert(of[0] == "window.first"@ && of[1] == "window.last"@);
            assert(of[2] == "window.avg"@ && of[3] == "window.median"@);
            assert(of[4] == "window.range"@ && of[5] == "window.stddev"@);
            assert(of[6] == "window.variance"@);
        }
    }
}

/// An aggregate that is the whole of a line is one of the query's.
proof fn lemma_call_listed(query: Query, k: int)
    requires
        0 <= k < query.outcome@.len(),
        assigned(query.outcome@[k]) is Some,
        is_bare(part_in(query.outcome@[k])),
    ensures
        is_called_at(query, part_in(query.outcome@[k]).at),
{
    let lines = query.outcome@;
    let said = said(lines[k]);
    let of = part_in(lines[k]);
    lemma_line_listed(lines, k);
    let parts = parts_of(lines);
    let i = choose|i: int| 0 <= i < parts.len() && parts[i] == said;
    let lists = parts.map_values(|p: Part| aggregates(p));
    if let (Kind::Compare(a, _, b, _), Kind::Call(call)) = (said.is, of.is) {
        assert(*b == of);
        lemma_is_aggregate(call.name@);
        assert(aggregates(of) =~= seq![(of.at, call)]);
        let j = aggregates(*a).len() as int;
        assert(aggregates(said)[j] == (of.at, call));
        assert(lists[i] == aggregates(said));
        lemma_in_all(lists, i, j);
        let h = choose|h: int|
            0 <= h < calls_of(query).len() && calls_of(query)[h] == (of.at, call);
        assert(calls_of(query)[h].0 == of.at);
    }
}

/// The rows of the groups of a query are rows that the meaning allows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rows_allowed(
    l: Lowering,
    ctx: Pages,
    m: int,
    w: World,
    at: Scope,
    out: Table,
)
    requires
        plain_rule(ctx),
        first_is_free(ctx),
        aggregates_alone(ctx.query),
        in_turn(ctx.query.outcome@, m),
        are_rows_of(l, ctx, m, w, at, out),
    ensures
        rows_allowed(l, ctx, w, at, out),
{
    hide(plain_rule);
    hide(first_is_free);
    hide(are_groups_of);
    hide(found_gives);
    hide(shown);
    hide(found_of);
    hide(condition_met);
    hide(rows_fit);
    hide(rows_ended);
    hide(calls_of);
    hide(is_total);
    let groups = choose|groups: Seq<Group>| #[trigger]
        are_groups_of(ctx, groups) && are_kept(l, ctx, m, w, at, groups, out);
    let met = |f: Found| condition_met(f.asked, ctx.query.condition@);
    let totals = choose|totals: Seq<Map<ByteSpan, Value>>|
        #![trigger found_by(ctx, groups, totals)]
        {
            &&& totals.len() == groups.len()
            &&& forall|i: int|
                0 <= i < groups.len() ==> totals_allowed(
                    ctx,
                    ctx.query.outcome@,
                    m,
                    groups[i],
                    #[trigger] totals[i],
                )
            &&& rows_fit(
                l,
                Ctx::Grouped,
                w,
                at,
                out,
                found_by(ctx, groups, totals).filter(
                    |f: Found| condition_met(f.asked, ctx.query.condition@),
                ),
            )
            &&& rows_ended(ctx, out, met_by(ctx, groups, totals), groups, totals)
        };
    assert forall|n: int| 0 <= n < groups.len() implies totals_fit(
        ctx,
        (#[trigger] groups[n]).members,
        totals[n],
    ) by {
        assert(totals_allowed(ctx, ctx.query.outcome@, m, groups[n], totals[n]));
        let calls = calls_of(ctx.query);
        assert forall|i: int| 0 <= i < calls.len() implies totals[n].contains_key(
            (#[trigger] calls[i]).0,
        ) && is_total(ctx, groups[n].members, calls[i].1, totals[n][calls[i].0]) by {
            let k = choose|k: int|
                #![trigger ctx.query.outcome@[k]]
                0 <= k < ctx.query.outcome@.len() && (assigned(ctx.query.outcome@[k]) matches Some(
                    (_, of),
                ) && of.at == calls[i].0 && of.is == Kind::Call(calls[i].1) && is_bare(of));
            assert(k < m);
        }
        assert forall|at: ByteSpan| #[trigger] totals[n].contains_key(at) implies is_called_at(
            ctx.query,
            at,
        ) by {
            let k = choose|k: int| 0 <= k < m && part_in(#[trigger] ctx.query.outcome@[k]).at == at;
            lemma_call_listed(ctx.query, k);
        }
    }
    lemma_groups_allowed(ctx, groups, totals);
    assert(are_met(ctx, groups, totals));
}

// ---- The rows of a query that does not group
/// Some things in another order.
pub(super) open spec fn moved<A>(of: Seq<A>, at: Seq<int>) -> Seq<A> {
    at.map_values(|i: int| of[i])
}

/// Whether the ids of the events tell the rows apart for which the condition is met: an event has
/// an id, and no other has it. The lowering keeps one row for each choice of ids
/// (`kept_once::is_once`), and the meaning one for each choice of events.
pub(super) open spec fn ids_apart(l: Lowering, ctx: Pages, ids: Seq<int>) -> bool {
    forall|groups: Seq<Group>| #[trigger]
        are_groups_of(ctx, groups) ==> ids_by(l, ids, those_met(ctx, groups)).no_duplicates()
}

/// The same of a query that does not group ([`rows_allowed`]): what the plan's columns have and
/// what the meaning gives are of one list, the detections for which the condition is met, in some
/// order.
pub(super) open spec fn events_allowed(
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    out: Table,
) -> bool {
    exists|groups: Seq<Group>, to: Seq<int>|
        {
            let found = #[trigger] moved(those_met(ctx, groups), to);
            &&& are_groups_of(ctx, groups)
            &&& is_order(to, those_met(ctx, groups).len())
            &&& rows_fit(l, Ctx::Above, w, at, out, found)
            &&& found_gives(ctx, found.map_values(|f: Found| shown(ctx, f)))
        }
}

/// What the meaning allows it allows in any order, where the query sorts nothing.
proof fn lemma_gives_moved(ctx: Pages, rows: Seq<Shown>, to: Seq<int>)
    requires
        ends_there(ctx.query),
        found_gives(ctx, rows),
        is_order(to, rows.len()),
    ensures
        found_gives(ctx, moved(rows, to)),
{
    hide(shown);
    let found = choose|found: Seq<Found>| #[trigger]
        is_found(ctx, found) && rows == found.map_values(|f: Found| shown(ctx, f));
    let after = moved(found, to);
    assert(sorts(ctx.query).len() == 0) by {
        assert(ctx.query.order@.map_values(|s: opentide_yaral::reading::Sorted| s.by@)
            =~= Seq::empty());
    }
    assert(is_found(ctx, after)) by {
        let (kept, once, ordered) = choose|kept: Seq<Found>, once: Seq<Found>, ordered: Seq<Found>|
            {
                &&& #[trigger] is_kept(ctx, kept)
                &&& #[trigger] super::meaning::stages::after::is_deduped(ctx, kept, once)
                &&& #[trigger] is_in_order(ctx, once, ordered)
                &&& found == super::meaning::stages::after::limited(ordered, ctx.query.limit@)
            };
        assert(found == ordered);
        assert(is_in_order(ctx, once, after)) by {
            let by = sorts(ctx.query);
            let parts = by.map_values(|s: (opentide_yaral::reading::Part, bool)| s.0);
            let keys = once.map_values(|f: Found| super::meaning::stages::after::key_on(f, parts));
            let down = by.map_values(|s: (opentide_yaral::reading::Part, bool)| s.1);
            let was = choose|was: Seq<int>| #[trigger]
                is_order(was, once.len()) && super::meaning::stages::after::is_sorted_by(
                    ctx.base.env,
                    keys,
                    down,
                    was,
                ) && ordered == was.map_values(|i: int| once[i]);
            let now = moved(was, to);
            assert forall|i: int, j: int| 0 <= i < j < now.len() implies #[trigger] now[i]
                != #[trigger] now[j] by {
                assert(to[i] != to[j]);
                assert(was[to[i]] != was[to[j]]);
            }
            assert(is_order(now, once.len()));
            assert(super::meaning::stages::after::is_sorted_by(ctx.base.env, keys, down, now));
            assert(after =~= now.map_values(|i: int| once[i]));
        }
        assert(after == super::meaning::stages::after::limited(after, ctx.query.limit@));
    }
    assert(moved(rows, to) =~= after.map_values(|f: Found| shown(ctx, f)));
}

/// One of each of some keys that differ is all of them.
proof fn lemma_each_is_all(keys: Seq<Seq<Key>>, which: Seq<int>)
    requires
        keys.no_duplicates(),
        one_of_each(keys, which),
    ensures
        is_order(which, keys.len()),
{
    let all = Seq::new(keys.len(), |i: int| i);
    assert forall|i: int, j: int| 0 <= i < j < which.len() implies #[trigger] which[i]
        != #[trigger] which[j] by {
        assert(keys[which[i]] != keys[which[j]]);
    }
    assert(which.no_duplicates());
    assert(all.no_duplicates());
    which.unique_seq_to_set();
    all.unique_seq_to_set();
    assert(which.to_set() =~= all.to_set()) by {
        assert forall|k: int| which.to_set().contains(k) implies all.to_set().contains(k) by {
            let i = choose|i: int| 0 <= i < which.len() && which[i] == k;
            assert(0 <= which[i] < keys.len());
            assert(all[k] == k);
        }
        assert forall|k: int| all.to_set().contains(k) implies which.to_set().contains(k) by {
            let i = choose|i: int| 0 <= i < all.len() && all[i] == k;
            assert(super::meaning::stages::after::has_picked(keys, which, keys[k]));
            let n = choose|n: int| 0 <= n < which.len() && keys[#[trigger] which[n]] == keys[k];
            assert(which[n] == k);
        }
    }
}

/// The rows of a query that does not group are rows that the meaning allows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_events_allowed(
    l: Lowering,
    ctx: Pages,
    once: Option<Seq<int>>,
    w: World,
    at: Scope,
    groups: Seq<Group>,
    out: Table,
)
    requires
        plain_rule(ctx),
        first_is_free(ctx),
        aggregates_alone(ctx.query),
        in_turn(ctx.query.outcome@, 0),
        are_groups_of(ctx, groups),
        once matches Some(ids) ==> ids_apart(l, ctx, ids),
        are_events_of(l, ctx, once, w, at, groups, out),
    ensures
        events_allowed(l, ctx, w, at, out),
{
    hide(first_is_free);
    hide(are_groups_of);
    hide(found_gives);
    hide(shown);
    hide(found_of);
    hide(condition_met);
    hide(rows_fit);
    hide(calls_of);
    hide(is_total);
    let met = those_met(ctx, groups);
    let none = Seq::new(groups.len(), |i: int| Map::<ByteSpan, Value>::empty());
    assert(calls_of(ctx.query).len() == 0) by {
        if calls_of(ctx.query).len() > 0 {
            let call = calls_of(ctx.query)[0];
            let k = choose|k: int|
                #![trigger ctx.query.outcome@[k]]
                0 <= k < ctx.query.outcome@.len() && (assigned(ctx.query.outcome@[k]) matches Some(
                    (_, of),
                ) && of.at == call.0 && of.is == Kind::Call(call.1) && is_bare(of));
            assert(k < 0);
        }
    }
    lemma_groups_allowed(ctx, groups, none);
    let rows = met.map_values(|f: Found| shown(ctx, f));
    assert(found_gives(ctx, rows));
    let (to, after) = match once {
        None => {
            let to = Seq::new(met.len(), |i: int| i);
            assert(moved(met, to) =~= met);
            (to, met)
        },
        Some(ids) => {
            let (less, after) = choose|less: Table, after: Seq<Found>| #[trigger]
                is_once(l, ids, less, met, out, after) && rows_fit(
                    l,
                    Ctx::Above,
                    w,
                    at,
                    out,
                    after,
                );
            let keys = ids_by(l, ids, met);
            let to = choose|to: Seq<int>| #[trigger]
                one_of_each(keys, to) && out == those(less, to) && after == to.map_values(
                    |i: int| met[i],
                );
            lemma_each_is_all(keys, to);
            (to, after)
        },
    };
    assert(after == moved(met, to));
    lemma_gives_moved(ctx, rows, to);
    assert(moved(rows, to) =~= after.map_values(|f: Found| shown(ctx, f)));
}

} // verus!
