//! Which event of a group stands first is free, for the rule of `yaral::rule_asked`.
//!
//! What is proved ([`lemma_first_free`]): `allowed::first_is_free` holds of that rule where the
//! value that `match` groups by is a text in each group, as an address is. What is counted of a
//! group, the events behind it and the values that an aggregate `count` may have are those of its
//! events in any order ([`lemma_same_counts`], [`lemma_same_total`]); and the rule's `outcome` and
//! `condition` read no event of the group but by these. It is proved of this rule and not of each
//! rule whose parts outside an aggregate read the things of `match` alone.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::keys::as_keys;
use opentide_semantics::value::{Key, Text, Value, key};
use opentide_yaral::reading::{Call, Kind, Part, Path, Query, Says};
use vstd::prelude::*;
use vstd::seq_lib::group_to_multiset_ensures;

use super::allowed::{alike, first_is_free, is_group_of};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{first_of, found_of, group_asked, ids_all, ids_in, shown};
use super::meaning::stages::conditions::{
    condition_met, count_of, countable, counts_of, rows_met, values_met,
};
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of};
use super::meaning::stages::groups::Group;
use super::meaning::stages::outcomes::{
    argument, assign_all, calls_of, column, counted, is_total, totals_fit,
};
use super::meaning::stages::reads::{match_by, variables};
use super::meaning::{atom, eaches_of, holds, tested, typing, value_in};
use super::rule_asked::{is_rule_of_two, names_told, said};
use super::rule_met::is_over;
use super::shown::{is_of_match, part_in};

verus! {

// ---- Some events in another order
/// Whether two lists have the same members.
spec fn have_same<T>(a: Seq<T>, b: Seq<T>) -> bool {
    forall|m: T| #![trigger a.contains(m)] #![trigger b.contains(m)] a.contains(m) == b.contains(m)
}

proof fn lemma_have_same<T>(a: Seq<T>, b: Seq<T>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        have_same(a, b),
{
    broadcast use group_to_multiset_ensures;

    assert forall|m: T|
        #![trigger a.contains(m)]
        #![trigger b.contains(m)]
        a.contains(m) == b.contains(m) by {
        assert(a.contains(m) <==> a.to_multiset().count(m) > 0);
        assert(b.contains(m) <==> b.to_multiset().count(m) > 0);
    }
}

/// The members of a list are its last and those before it.
proof fn lemma_last_or<T>(a: Seq<T>, m: T)
    requires
        a.len() > 0,
    ensures
        a.contains(m) == (a.drop_last().contains(m) || a.last() == m),
{
    if a.contains(m) {
        let i = choose|i: int| 0 <= i < a.len() && a[i] == m;
        if i < a.len() - 1 {
            assert(a.drop_last()[i] == m);
        }
    }
    if a.drop_last().contains(m) {
        let i = choose|i: int| 0 <= i < a.drop_last().len() && a.drop_last()[i] == m;
        assert(a[i] == m);
    }
    if a.last() == m {
        assert(a[a.len() - 1] == m);
    }
}

/// Whether a row of a variable is that of one of some events.
spec fn has_row(members: Seq<Member>, var: Text, row: nat) -> bool {
    exists|m: Member| #[trigger]
        members.contains(m) && m.picks.contains_key(var) && m.picks[var].row == row
}

proof fn lemma_rows_met(members: Seq<Member>, var: Text)
    ensures
        forall|row: nat| #[trigger]
            rows_met(members, var).contains(row) == has_row(members, var, row),
    decreases members.len(),
{
    broadcast use vstd::set::group_set_lemmas;

    if members.len() > 0 {
        let less = members.drop_last();
        let last = members.last();
        lemma_rows_met(less, var);
        let before = rows_met(less, var);
        assert(rows_met(members, var) == if last.picks.contains_key(var) {
            before.insert(last.picks[var].row)
        } else {
            before
        });
        assert forall|row: nat| #[trigger]
            rows_met(members, var).contains(row) == has_row(members, var, row) by {
            if has_row(less, var, row) {
                let m = choose|m: Member| #[trigger]
                    less.contains(m) && m.picks.contains_key(var) && m.picks[var].row == row;
                lemma_last_or(members, m);
                assert(members.contains(m));
            }
            lemma_last_or(members, last);
            if has_row(members, var, row) {
                let m = choose|m: Member| #[trigger]
                    members.contains(m) && m.picks.contains_key(var) && m.picks[var].row == row;
                lemma_last_or(members, m);
                if less.contains(m) {
                    assert(has_row(less, var, row));
                    assert(before.contains(row));
                }
                assert(rows_met(members, var).contains(row));
            }
            if rows_met(members, var).contains(row) {
                if before.contains(row) {
                    assert(has_row(less, var, row));
                } else {
                    assert(members.contains(last) && last.picks.contains_key(var));
                    assert(last.picks[var].row == row);
                }
                assert(has_row(members, var, row));
            }
        }
    }
}

/// Whether a key is of what one of some events holds of a placeholder.
spec fn has_held(members: Seq<Member>, x: Text, sharing: Set<Text>, any_has: bool, k: Key) -> bool {
    exists|m: Member| #[trigger]
        members.contains(m) && m.held.values.contains_key(x) && (any_has || sharing.subset_of(
            m.picks.dom(),
        )) && key(m.held.values[x]) == k
}

proof fn lemma_values_met(members: Seq<Member>, x: Text, sharing: Set<Text>, any_has: bool)
    ensures
        forall|k: Key| #[trigger]
            values_met(members, x, sharing, any_has).contains(k) == has_held(
                members,
                x,
                sharing,
                any_has,
                k,
            ),
    decreases members.len(),
{
    broadcast use vstd::set::group_set_lemmas;

    if members.len() > 0 {
        let less = members.drop_last();
        let last = members.last();
        lemma_values_met(less, x, sharing, any_has);
        let before = values_met(less, x, sharing, any_has);
        let counts = last.held.values.contains_key(x) && (any_has || sharing.subset_of(
            last.picks.dom(),
        ));
        assert(values_met(members, x, sharing, any_has) == if counts {
            before.insert(key(last.held.values[x]))
        } else {
            before
        });
        assert forall|k: Key| #[trigger]
            values_met(members, x, sharing, any_has).contains(k) == has_held(
                members,
                x,
                sharing,
                any_has,
                k,
            ) by {
            let fits = |m: Member|
                m.held.values.contains_key(x) && (any_has || sharing.subset_of(m.picks.dom()))
                    && key(m.held.values[x]) == k;
            if has_held(less, x, sharing, any_has, k) {
                let m = choose|m: Member| #[trigger] less.contains(m) && fits(m);
                lemma_last_or(members, m);
                assert(members.contains(m));
            }
            lemma_last_or(members, last);
            if has_held(members, x, sharing, any_has, k) {
                let m = choose|m: Member| #[trigger] members.contains(m) && fits(m);
                lemma_last_or(members, m);
                if less.contains(m) {
                    assert(has_held(less, x, sharing, any_has, k));
                    assert(before.contains(k));
                }
                assert(values_met(members, x, sharing, any_has).contains(k));
            }
            if values_met(members, x, sharing, any_has).contains(k) {
                if before.contains(k) {
                    assert(has_held(less, x, sharing, any_has, k));
                } else {
                    assert(members.contains(last) && counts);
                    assert(key(last.held.values[x]) == k);
                }
                assert(has_held(members, x, sharing, any_has, k));
            }
        }
    }
}

/// Whether a text names an event of one of some choices.
spec fn has_id(ctx: Pages, members: Seq<Member>, id: Text) -> bool {
    exists|m: Member| #[trigger]
        members.contains(m) && ids_in(ctx, m, variables(ctx.query)).contains(id)
}

proof fn lemma_ids_all(ctx: Pages, members: Seq<Member>)
    ensures
        forall|id: Text| #[trigger] ids_all(ctx, members).contains(id) == has_id(ctx, members, id),
    decreases members.len(),
{
    hide(ids_in);
    hide(variables);
    broadcast use vstd::set::group_set_lemmas;

    if members.len() > 0 {
        let less = members.drop_last();
        let last = members.last();
        lemma_ids_all(ctx, less);
        let before = ids_all(ctx, less);
        let here = ids_in(ctx, last, variables(ctx.query));
        assert(ids_all(ctx, members) == before.union(here));
        assert forall|id: Text| #[trigger]
            ids_all(ctx, members).contains(id) == has_id(ctx, members, id) by {
            if has_id(ctx, less, id) {
                let m = choose|m: Member| #[trigger]
                    less.contains(m) && ids_in(ctx, m, variables(ctx.query)).contains(id);
                lemma_last_or(members, m);
                assert(members.contains(m));
            }
            lemma_last_or(members, last);
            if has_id(ctx, members, id) {
                let m = choose|m: Member| #[trigger]
                    members.contains(m) && ids_in(ctx, m, variables(ctx.query)).contains(id);
                lemma_last_or(members, m);
                if less.contains(m) {
                    assert(has_id(ctx, less, id));
                    assert(before.contains(id));
                }
                assert(ids_all(ctx, members).contains(id));
            }
            if ids_all(ctx, members).contains(id) {
                if before.contains(id) {
                    assert(has_id(ctx, less, id));
                } else {
                    assert(members.contains(last) && here.contains(id));
                }
                assert(has_id(ctx, members, id));
            }
        }
    }
}

/// What is counted of some events, and the events behind them, are the same in another order.
pub(super) proof fn lemma_same_counts(ctx: Pages, a: Seq<Member>, b: Seq<Member>, names: Seq<Text>)
    requires
        a.to_multiset() == b.to_multiset(),
    ensures
        counts_of(ctx, a, names) == counts_of(ctx, b, names),
        ids_all(ctx, a) == ids_all(ctx, b),
    decreases names.len(),
{
    hide(ids_in);
    hide(variables);
    lemma_have_same(a, b);
    lemma_ids_all(ctx, a);
    lemma_ids_all(ctx, b);
    assert forall|id: Text| ids_all(ctx, a).contains(id) == ids_all(ctx, b).contains(id) by {
        assert(has_id(ctx, a, id) == has_id(ctx, b, id));
    }
    assert(ids_all(ctx, a) =~= ids_all(ctx, b));
    if names.len() > 0 {
        lemma_same_counts(ctx, a, b, names.drop_last());
        lemma_same_count(ctx, a, b, names.last());
    }
}

proof fn lemma_same_count(ctx: Pages, a: Seq<Member>, b: Seq<Member>, name: Text)
    requires
        have_same(a, b),
    ensures
        count_of(ctx, a, name) == count_of(ctx, b, name),
{
    hide(variables);
    assert forall|var: Text| #[trigger] rows_met(a, var) == rows_met(b, var) by {
        lemma_rows_met(a, var);
        lemma_rows_met(b, var);
        assert forall|row: nat|
            rows_met(a, var).contains(row) == rows_met(b, var).contains(row) by {
            assert(has_row(a, var, row) == has_row(b, var, row));
        }
        assert(rows_met(a, var) =~= rows_met(b, var));
    }
    assert forall|x: Text, sharing: Set<Text>, any_has: bool| #[trigger]
        values_met(a, x, sharing, any_has) == values_met(b, x, sharing, any_has) by {
        lemma_values_met(a, x, sharing, any_has);
        lemma_values_met(b, x, sharing, any_has);
        assert forall|k: Key|
            values_met(a, x, sharing, any_has).contains(k) == values_met(
                b,
                x,
                sharing,
                any_has,
            ).contains(k) by {
            assert(has_held(a, x, sharing, any_has, k) == has_held(b, x, sharing, any_has, k));
        }
        assert(values_met(a, x, sharing, any_has) =~= values_met(b, x, sharing, any_has));
    }
}

/// A `count` of some events is that of them in another order.
pub(super) proof fn lemma_same_total(
    ctx: Pages,
    a: Seq<Member>,
    b: Seq<Member>,
    call: Call,
    v: Value,
)
    requires
        a.to_multiset() == b.to_multiset(),
        call.name@ == "count"@,
    ensures
        is_total(ctx, a, call, v) == is_total(ctx, b, call, v),
{
    broadcast use group_to_multiset_ensures;

    reveal_strlit("count");
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
    assert(a.len() == a.to_multiset().len() && b.len() == b.to_multiset().len());
    if let Some(arg) = argument(call, 0) {
        let p = |m: Member| counted(ctx, m, arg);
        opentide_semantics::algebra::seqs::lemma_filter_permuted(a, b, p);
        assert(a.filter(p).len() == a.filter(p).to_multiset().len());
        assert(b.filter(p).len() == b.filter(p).to_multiset().len());
        assert(column(ctx, a, argument(call, 0)).len() == a.filter(p).len());
        assert(column(ctx, b, argument(call, 0)).len() == b.filter(p).len());
    }
    let ignore = argument(call, 1) matches Some(flag) && flag.is == Kind::Bool(true);
}

// ---- The rule
/// Whether each group of a query is of a text, as `match: $ip over 5m` gives one: an address; and
/// no event of it gives `$n`, which `events` does not name, a type.
pub(super) open spec fn groups_by_text(ctx: Pages) -> bool {
    forall|g: Group| #[trigger]
        is_group_of(ctx, g) ==> is_of_match(ctx, g) && g.values.len() == 1 && g.values[0] is Str
            && !first_of(g).held.typed.dom().contains("n"@)
}

/// What a test reads of `$n` or of a number is the same of both, and it is read as one value of no
/// type of an enum.
proof fn lemma_side_same(p: Asked, q: Asked, part: Part)
    requires
        q == (Asked { of: q.of, typed: q.typed, ..p }),
        !p.typed.dom().contains("n"@),
        !q.typed.dom().contains("n"@),
        part.is is Int || (part.is matches Kind::Variable(x) && x@ == "n"@),
    ensures
        value_in(p, part, 2, None) == value_in(q, part, 2, None),
        eaches_of(part).len() == 0,
        !(typing(p, part) is Enum) && !(typing(q, part) is Enum),
{
    assert(super::meaning::leaf(p, part, 2, None) == super::meaning::leaf(q, part, 2, None));
}

/// Whether `$n > 3` holds is the same of two things that are asked, where they differ in their events
/// alone, of which none gives `$n` a type.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_over_same(p: Asked, q: Asked, part: Part, by: int)
    requires
        q == (Asked { of: q.of, typed: q.typed, ..p }),
        !p.typed.dom().contains("n"@),
        !q.typed.dom().contains("n"@),
        is_over(part, by),
    ensures
        holds(p, part, 1) == holds(q, part, 1),
{
    hide(value_in);
    hide(typing);
    if let Kind::Compare(left, _, right, _) = part.is {
        lemma_side_same(p, q, *left);
        lemma_side_same(p, q, *right);
        assert(eaches_of(part).len() == 0);
        assert(atom(p, part, 1, None) == atom(q, part, 1, None));
        assert(tested(p, part, 1) == tested(q, part, 1));
    }
}

/// The `condition` of the rule reads what is counted of a group and what `$n` is.
#[verifier::spinoff_prover]
proof fn lemma_condition_same(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
    p: Asked,
    q: Asked,
)
    requires
        is_rule_of_two(query, a, b, login, id, ip),
        q == (Asked { of: q.of, typed: q.typed, ..p }),
        !p.typed.dom().contains("n"@),
        !q.typed.dom().contains("n"@),
        p.counts.dom().contains(a.of@),
        p.counts.dom().contains(b.of@),
    ensures
        condition_met(p, query.condition@) == condition_met(q, query.condition@),
{
    let all = said(query.condition@[0]);
    if let Kind::And(of) = all.is {
        assert(holds(p, of@[0], 1) == holds(q, of@[0], 1));
        assert(holds(p, of@[1], 1) == holds(q, of@[1], 1));
        lemma_over_same(p, q, of@[2], 3);
        assert(holds(p, all, 0) == holds(q, all, 0)) by {
            assert forall|i: int| 0 <= i < of@.len() implies holds(p, #[trigger] of@[i], 1)
                == holds(q, of@[i], 1) by {
                assert(i == 0 || i == 1 || i == 2);
            }
        }
    }
    assert(query.condition@[0].says == Says::Part(all));
}

/// One count for each of some names.
pub(super) proof fn lemma_counts_each(ctx: Pages, members: Seq<Member>, names: Seq<Text>)
    ensures
        forall|name: Text| #[trigger]
            counts_of(ctx, members, names).dom().contains(name) == names.contains(name),
    decreases names.len(),
{
    broadcast use {vstd::set::group_set_lemmas, vstd::map::group_map_lemmas};

    if names.len() > 0 {
        let before = counts_of(ctx, members, names.drop_last());
        lemma_counts_each(ctx, members, names.drop_last());
        assert(counts_of(ctx, members, names).dom() == before.dom().insert(names.last()));
        assert forall|name: Text| #[trigger]
            counts_of(ctx, members, names).dom().contains(name) == names.contains(name) by {
            lemma_last_or(names, name);
        }
    }
}

/// It is free which event of a group of the rule stands first.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_first_free(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        names_told(a, b, ip),
        !ctx.base.search,
        groups_by_text(ctx),
        // Each event is counted by its name, which is no table's.
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
    ensures
        first_is_free(ctx),
{
    hide(countable);
    hide(is_group_of);
    hide(variables);
    hide(is_total);
    hide(condition_met);
    let query = ctx.query;
    let count = part_in(query.outcome@[0]);
    let call = match count.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    };
    super::rule_asked::lemma_rule_denies(query, a, b, login, id, ip);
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
        lemma_same_total(ctx, x.members, y.members, call, totals[count.at]);
        assert(totals_fit(ctx, y.members, totals)) by {
            assert(calls_of(query)[0] == (count.at, call));
        }
        let (p, q) = (group_asked(ctx, x, totals), group_asked(ctx, y, totals));
        assert(q == (Asked { of: q.of, typed: q.typed, ..p }));
        let lines = query.outcome@;
        assert(assign_all(p, lines) == assign_all(q, lines)) by {
            assert(lines.drop_last() =~= Seq::empty());
            assert(totals.contains_key(count.at)) by {
                assert(calls_of(query)[0] == (count.at, call));
            }
            assert(super::meaning::value(p, count, 0) == totals[count.at]);
            assert(super::meaning::value(q, count, 0) == totals[count.at]);
            assert(p.held == q.held);
            assert(lines.last() == lines[0]);
            assert(assign_all(p, lines.drop_last()) == p.held);
            assert(assign_all(q, lines.drop_last()) == q.held);
            assert(Asked { held: p.held, ..p } == p);
            assert(Asked { held: q.held, ..q } == q);
        }
        let (f, g) = (found_of(ctx, x, totals), found_of(ctx, y, totals));
        assert(g.asked == (Asked { of: g.asked.of, typed: g.asked.typed, ..f.asked }));
        lemma_counts_each(ctx, x.members, countable(query));
        lemma_condition_same(query, a, b, login, id, ip, f.asked, g.asked);
        assert(f.columns == g.columns && f.behind == g.behind);
        assert(shown(ctx, f) == shown(ctx, g)) by {
            reveal(shown);
        }
    }
}

} // verus!
