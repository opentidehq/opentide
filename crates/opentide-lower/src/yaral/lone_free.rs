//! Which event of a group stands first is free for the rule of `yaral::lone_rule`.
//!
//! What is proved ([`lemma_lone_free`]): `allowed::first_is_free` holds of that rule where each group
//! is of one address. Its two sums and its `condition` read the count and no event of the group, and
//! the count is the same of the events in any order (`free::lemma_same_total`).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Value, key};
use opentide_yaral::reading::{Kind, Operator, Part, Query, Says};
use vstd::prelude::*;

use super::allowed::{alike, first_is_free, is_group_of};
use super::free::{groups_by_text, lemma_counts_each, lemma_same_counts, lemma_same_total};
use super::lone_rule::counts_once;
use super::meaning::asked::Asked;
use super::meaning::stages::after::{found_of, group_asked, ids_all, shown};
use super::meaning::stages::conditions::{condition_met, countable};
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::Group;
use super::meaning::stages::outcomes::{assign_all, calls_of, is_total, totals_fit};
use super::meaning::stages::reads::variables;
use super::meaning::{
    atom, chain, eaches_of, grouped_side, holds, reach, reach_under, tested, typing, value,
    value_in,
};
use super::parts::children;
use super::rule_asked::said;
use super::rule_met::{is_both, is_rule, is_sum};
use super::shown::{name_in, part_in};

verus! {

/// Whether two things that are asked differ in their events alone, of which none gives `$n` a type.
spec fn same_but_events(p: Asked, q: Asked) -> bool {
    &&& q == (Asked { of: q.of, typed: q.typed, ..p })
    &&& !p.typed.dom().contains("n"@)
    &&& !q.typed.dom().contains("n"@)
}

/// `$n` and a number are the same of both.
proof fn lemma_leaf_same(p: Asked, q: Asked, part: Part)
    requires
        same_but_events(p, q),
        part.is is Variable || part.is is Int,
    ensures
        value_in(p, part, 1, None) == value_in(q, part, 1, None),
{
    assert(super::meaning::leaf(p, part, 1, None) == super::meaning::leaf(q, part, 1, None));
}

/// What `$n + 1` is, by the values of its two parts.
proof fn lemma_sum_value(q: Asked, part: Part, first: Part, last: Part)
    requires
        part.is matches Kind::Math(a, rest) && *a == first && rest@.len() == 1 && rest@[0].0 is Add
            && rest@[0].1 == last,
        children(first).len() == 0 && children(last).len() == 0,
        first.is is Variable && last.is is Int,
        !q.totals.dom().contains(part.at),
    ensures
        value(q, part, 0) == super::meaning::applied(
            Operator::Add,
            value_in(q, first, 1, None),
            value_in(q, last, 1, None),
        ),
{
    hide(super::meaning::towers);
    hide(super::meaning::applied);
    reveal_with_fuel(super::meaning::calculated, 3);
    reveal_with_fuel(value_in, 3);
    lemma_low(part, first, last);
}

/// `$n + 1` is the same of both.
proof fn lemma_sum_same(p: Asked, q: Asked, part: Part, by: int)
    requires
        same_but_events(p, q),
        is_sum(part, by),
    ensures
        value(p, part, 0) == value(q, part, 0),
{
    if let Kind::Math(first, rest) = part.is {
        let last = rest@[0].1;
        lemma_leaf_same(p, q, *first);
        lemma_leaf_same(p, q, last);
        if !p.totals.dom().contains(part.at) {
            lemma_sum_value(p, part, *first, last);
            lemma_sum_value(q, part, *first, last);
        }
    }
}

/// Such a sum does not put too many terms above one another.
proof fn lemma_low(part: Part, first: Part, last: Part)
    requires
        part.is matches Kind::Math(a, rest) && *a == first && rest@.len() == 1 && rest@[0].1
            == last,
        children(first).len() == 0 && children(last).len() == 0,
        first.is is Variable && last.is is Int,
    ensures
        !super::meaning::towers(part, 0),
{
    reveal_with_fuel(reach, 3);
    reveal_with_fuel(reach_under, 4);
    assert(children(part) =~= seq![first, last]);
}

/// So is `$e and $n > 3`.
#[verifier::spinoff_prover]
proof fn lemma_condition_same(query: Query, p: Asked, q: Asked)
    requires
        is_rule(query),
        same_but_events(p, q),
        p.counts.dom().contains("e"@),
    ensures
        condition_met(p, query.condition@) == condition_met(q, query.condition@),
{
    let all = said(query.condition@[0]);
    assert(is_both(all));
    if let Kind::And(of) = all.is {
        assert(holds(p, of@[0], 1) == holds(q, of@[0], 1));
        let more = of@[1];
        if let Kind::Compare(left, _, right, _) = more.is {
            assert(value_in(p, *left, 2, None) == value_in(q, *left, 2, None));
            assert(value_in(p, *right, 2, None) == value_in(q, *right, 2, None));
            assert(eaches_of(*left) =~= Seq::empty());
            assert(eaches_of(*right) =~= Seq::empty());
            assert(eaches_of(more).len() == 0);
            assert(typing(p, *left) is Unknown && typing(q, *left) is Unknown);
            assert(!(typing(p, *right) is Enum) && !(typing(q, *right) is Enum));
            assert(grouped_side(p, *left) is None && grouped_side(q, *left) is None);
            assert(grouped_side(p, *right) is None && grouped_side(q, *right) is None);
            assert(atom(p, more, 1, None) == atom(q, more, 1, None));
            assert(tested(p, more, 1) == tested(q, more, 1));
        }
        assert(holds(p, more, 1) == holds(q, more, 1));
        assert(holds(p, all, 0) == holds(q, all, 0)) by {
            assert forall|i: int| 0 <= i < of@.len() implies holds(p, #[trigger] of@[i], 1)
                == holds(q, of@[i], 1) by {
                assert(i == 0 || i == 1);
            }
        }
    }
    assert(query.condition@[0].says == Says::Part(all));
}

/// What the variables hold after each line is the same of both.
#[verifier::spinoff_prover]
proof fn lemma_held_same(query: Query, p: Asked, q: Asked, k: int)
    requires
        is_rule(query),
        counts_once(query),
        same_but_events(p, q),
        p.totals.contains_key(part_in(query.outcome@[0]).at),
        0 <= k <= 3,
    ensures
        assign_all(p, query.outcome@.take(k)) == assign_all(q, query.outcome@.take(k)),
    decreases k,
{
    let lines = query.outcome@;
    if k > 0 {
        lemma_held_same(query, p, q, k - 1);
        let now = lines.take(k);
        assert(now.last() == lines[k - 1]);
        assert(now.drop_last() =~= lines.take(k - 1));
        let held = assign_all(p, lines.take(k - 1));
        let (one, two) = (Asked { held, ..p }, Asked { held, ..q });
        assert(two == (Asked { of: two.of, typed: two.typed, ..one }));
        let of = part_in(lines[k - 1]);
        if k == 1 {
            assert(value(one, of, 0) == p.totals[of.at]);
            assert(value(two, of, 0) == p.totals[of.at]);
        } else {
            lemma_sum_same(one, two, of, k - 1);
        }
        assert(k - 1 == 0 || k - 1 == 1 || k - 1 == 2);
    }
}

/// It is free which event of a group of the rule stands first.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_free(ctx: Pages)
    requires
        is_rule(ctx.query),
        counts_once(ctx.query),
        !ctx.base.search,
        groups_by_text(ctx),
    ensures
        first_is_free(ctx),
{
    hide(countable);
    hide(is_group_of);
    hide(variables);
    hide(is_total);
    hide(condition_met);
    hide(is_sum);
    hide(is_both);
    let query = ctx.query;
    let (at, call) = calls_of(query)[0];
    assert forall|x: Group, y: Group, totals: Map<ByteSpan, Value>|
        #![trigger found_of(ctx, x, totals), found_of(ctx, y, totals)]
        is_group_of(ctx, x) && is_group_of(ctx, y) && alike(x, y) && totals_fit(
            ctx,
            x.members,
            totals,
        ) implies {
        &&& totals_fit(ctx, y.members, totals)
        &&& shown(ctx, found_of(ctx, x, totals)) == shown(ctx, found_of(ctx, y, totals))
        &&& condition_met(found_of(ctx, x, totals).asked, query.condition@) == condition_met(
            found_of(ctx, y, totals).asked,
            query.condition@,
        )
    } by {
        assert(x.values =~= y.values) by {
            assert(as_keys(x.values)[0] == key(x.values[0]));
            assert(as_keys(y.values)[0] == key(y.values[0]));
        }
        lemma_same_counts(ctx, x.members, y.members, countable(query));
        lemma_same_total(ctx, x.members, y.members, call, totals[at]);
        assert(totals.contains_key(calls_of(query)[0].0));
        assert(totals_fit(ctx, y.members, totals));
        let (p, q) = (group_asked(ctx, x, totals), group_asked(ctx, y, totals));
        assert(same_but_events(p, q));
        lemma_held_same(query, p, q, 3);
        assert(query.outcome@.take(3) =~= query.outcome@);
        let (f, g) = (found_of(ctx, x, totals), found_of(ctx, y, totals));
        assert(same_but_events(f.asked, g.asked));
        lemma_counts_each(ctx, x.members, countable(query));
        lemma_condition_same(query, f.asked, g.asked);
        assert(f.columns == g.columns && f.behind == g.behind);
        assert(shown(ctx, f) == shown(ctx, g)) by {
            reveal(shown);
        }
    }
}

} // verus!
