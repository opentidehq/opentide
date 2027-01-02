//! That the premises of the theorem of a query that groups can be met together, by a rule.
//!
//! The rule is, with a `match` on one variable and two expressions that read one aggregate:
//!
//! ```text
//! match:     $ip over 5m
//! outcome:   $n = count($e.metadata.id)
//!            $a = $n + 1
//!            $b = $n + 2
//! condition: $e and $n > 3
//! ```
//!
//! What is proved ([`lemma_rule_met`]): `found_groups::groups_ask` holds of it, for every group
//! that is plain ([`is_plain`]: an address that is a text, an event, and an id for each row),
//! every row that shows the group and every value that the pages allow its aggregate. It takes
//! what the lowering has of such a rule as given ([`is_lowered`]: `$n` is a column of the
//! groups, `$e` the one input, which no row lacks) and that the world is the pages'
//! (`env_fits`); no lowering is run here. That the joined rows are the pages' (`are_joined`) is
//! not part of it.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one, over, value_at};
use opentide_yaral::reading::{Kind, Line, Operator, Part, Query, Says, Sign};
use vstd::prelude::*;

use super::aggs_read::asked_values;
use super::columns::none_optional;
use super::conditions::lines_ready;
use super::exists::{always_there, counted_input, counts_rows, named_ready};
use super::expr::{ready, test_ready};
use super::fits::{input_of, proved_in};
use super::found::{sets_of, values_by};
use super::found_groups::{are_totals, can_ask, groups_ask};
use super::group_row::{
    comes_before, env_fits, has_asked, in_turn, is_flat, lemma_told_apart, lines_asked,
    stand_apart, told_apart, told_from,
};
use super::grouped::{Aim, is_told, keys_shown, pages, shows_group, shows_key, values_fit};
use super::kinds::holds_enum;
use super::lines::{Steps, asked_at, assigned, is_bare, steps_through};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{first_of, group_asked};
use super::meaning::stages::conditions::{count_of, countable};
use super::meaning::stages::events::{Ctx as Pages, Member};
use super::meaning::stages::groups::{Group, Span};
use super::meaning::stages::reads::match_by;
use super::meaning::{exists_named, held, reach, reach_under, value, value_in};
use super::parts::children;
use super::shown::{
    is_named, is_steady, is_variable, lemma_counts, lemma_row_columns, lemma_shown_as, name_in,
    part_in, totals_allowed,
};
use super::totals::are_single;
use super::{Ctx, Lowering};

verus! {

// ---- The rule
/// `$n + 1`, or another number.
pub(super) open spec fn is_sum(part: Part, by: int) -> bool {
    part.is matches Kind::Math(first, rest) && is_variable(*first, "n"@) && rest@.len() == 1
        && rest@[0].0 is Add && (rest@[0].1.is matches Kind::Int(n) && n == by)
}

/// `$n > 3`.
pub(super) open spec fn is_over(part: Part, than: int) -> bool {
    part.is matches Kind::Compare(left, sign, right, _) && is_variable(*left, "n"@) && sign is Gt
        && (right.is matches Kind::Int(n) && n == than)
}

/// `$e and $n > 3`.
pub(super) open spec fn is_both(part: Part) -> bool {
    part.is matches Kind::And(of) && of@.len() == 2 && is_variable(of@[0], "e"@) && is_over(
        of@[1],
        3,
    )
}

/// Whether a part and the parts in it stand elsewhere than at a place.
pub(super) open spec fn stands_off(part: Part, at: ByteSpan) -> bool
    decreases part,
{
    part.at != at && forall|i: int|
        0 <= i < children(part).len() && is_smaller_than(children(part)[i], part) ==> stands_off(
            #[trigger] children(part)[i],
            at,
        )
}

/// Whether a query is the rule: its `match`, `outcome` and `condition`, with the count at a
/// place of its own.
pub(super) open spec fn is_rule(query: Query) -> bool {
    let lines = query.outcome@;
    let at = part_in(lines[0]).at;
    &&& match_by(query).len() == 1 && is_variable(match_by(query)[0], "ip"@)
    &&& lines.len() == 3
    &&& assigned(lines[0]) is Some && name_in(lines[0]) == "n"@
    &&& part_in(lines[0]).is matches Kind::Call(call) && call.name@ == "count"@
    &&& is_bare(part_in(lines[0]))
    &&& assigned(lines[1]) is Some && name_in(lines[1]) == "a"@ && is_sum(part_in(lines[1]), 1)
    &&& assigned(lines[2]) is Some && name_in(lines[2]) == "b"@ && is_sum(part_in(lines[2]), 2)
    &&& stands_off(part_in(lines[1]), at) && stands_off(part_in(lines[2]), at)
    &&& query.condition@.len() == 1
    &&& query.condition@[0].says matches Says::Part(part) && is_both(part) && stands_off(part, at)
    &&& countable(query).contains("e"@)
}

/// Whether the lowering has of the rule what its lines leave: the count is a column of the
/// groups from the first line on, and `$e` is the one input, which no row lacks.
pub(super) open spec fn is_lowered(steps: Steps) -> bool {
    let l = steps.at[3];
    &&& forall|k: int| 1 <= k <= 3 ==> (#[trigger] steps.at[k]).outcomes.has("n"@)
    &&& !l.outcomes.has("e"@)
    &&& !holds_enum(l, "n"@)
    &&& input_of(l, "e"@) matches Some(i) && none_optional(l, i)
    &&& forall|name: Text| (#[trigger] input_of(l, name)) is Some ==> name == "e"@
}

/// Whether a group is plain: the address of its key is a text, it has an event, and each row
/// has one id to count.
pub(super) open spec fn is_plain(ctx: Pages, g: Group) -> bool {
    &&& g.values.len() == 1 && g.values[0] is Str
    &&& count_of(ctx, g.members, "e"@) > 0
    &&& part_in(ctx.query.outcome@[0]).is matches Kind::Call(call) && are_single(
        asked_values(ctx, g.members, call),
    )
    // `$n` is no variable of `events`.
    &&& !first_of(g).held.typed.dom().contains("n"@)
}

// ---- What its parts read
proof fn lemma_names()
    ensures
        "n"@ != "a"@,
        "n"@ != "b"@,
        "a"@ != "b"@,
        "n"@ != "e"@,
        "%"@ + "n"@ != "e"@,
        is_flat("a"@),
        is_flat("b"@),
{
    reveal_strlit("n");
    reveal_strlit("a");
    reveal_strlit("b");
    reveal_strlit("e");
    reveal_strlit("%");
    assert("n"@[0] == 'n' && "a"@[0] == 'a' && "b"@[0] == 'b' && "e"@[0] == 'e');
    assert(("%"@ + "n"@).len() == 2);
}

/// `$n + 1` can be asked where `$n` is a column and has a whole number, and is worth the sum.
proof fn lemma_sum(l: Lowering, q: Asked, part: Part, by: int, at: ByteSpan)
    requires
        is_sum(part, by),
        stands_off(part, at),
        forall|other: ByteSpan| #[trigger] q.totals.contains_key(other) ==> other == at,
        l.outcomes.has("n"@),
        held(q, "n"@) is Int,
    ensures
        ready(l, Ctx::Grouped, q, part, 0),
        value(q, part, 0) == super::meaning::applied(Operator::Add, held(q, "n"@), Value::Int(by)),
        one(value(q, part, 0)) == value(q, part, 0),
{
    reveal_with_fuel(super::meaning::calculated, 3);
    reveal_with_fuel(reach, 3);
    reveal_with_fuel(reach_under, 4);
    reveal_with_fuel(value_in, 3);
    let of = children(part);
    assert(of.len() == 2);
    let (first, last) = (of[0], of[1]);
    assert(is_variable(first, "n"@) && last.is == Kind::Int(by as i64));
    assert(is_smaller_than(first, part));
    assert(is_smaller_than(last, part));
    assert(stands_off(first, at) && stands_off(last, at));
    assert(children(first).len() == 0 && children(last).len() == 0);
    assert(!super::meaning::towers(part, 0));
    assert(ready(l, Ctx::Grouped, q, first, 1));
    assert(ready(l, Ctx::Grouped, q, last, 1));
    assert(value_in(q, first, 1, None) == held(q, "n"@));
    assert(value_in(q, last, 1, None) == Value::Int(by));
}

/// An event variable that no row lacks can be tested where the group has an event of it.
pub(super) proof fn lemma_there(l: Lowering, q: Asked, part: Part, v: Text, at: ByteSpan)
    requires
        is_variable(part, v),
        stands_off(part, at),
        forall|other: ByteSpan| #[trigger] q.totals.contains_key(other) ==> other == at,
        !l.outcomes.has(v),
        input_of(l, v) matches Some(i) && none_optional(l, i),
        exists_named(q, v),
    ensures
        test_ready(l, Ctx::Grouped, q, part, 1),
{
    assert(always_there(l, Ctx::Grouped, part));
    assert(named_ready(l, Ctx::Grouped, q, part));
}

/// `$n > 3` can be asked where `$n` is a column with a whole number and counts no rows.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_over(l: Lowering, q: Asked, part: Part, at: ByteSpan)
    requires
        is_over(part, 3),
        stands_off(part, at),
        forall|other: ByteSpan| #[trigger] q.totals.contains_key(other) ==> other == at,
        l.outcomes.has("n"@),
        !holds_enum(l, "n"@),
        !counts_rows(l, children(part)[0]),
        held(q, "n"@) is Int,
        !q.typed.dom().contains("n"@),
    ensures
        test_ready(l, Ctx::Grouped, q, part, 1),
{
    let sides = children(part);
    let (left, right) = (sides[0], sides[1]);
    assert(is_smaller_than(left, part));
    assert(is_smaller_than(right, part));
    assert(stands_off(left, at) && stands_off(right, at));
    assert(children(left).len() == 0 && children(right).len() == 0);
    assert(ready(l, Ctx::Grouped, q, left, 2));
    assert(ready(l, Ctx::Grouped, q, right, 2));
    assert(value_in(q, left, 2, None) == held(q, "n"@));
    assert(value_in(q, right, 2, None) == Value::Int(3));
    assert(ready(l, Ctx::Grouped, q, part, 1));
}

/// `$e and $n > 3` can be asked where there is an event and `$n` has a whole number.
proof fn lemma_both(l: Lowering, q: Asked, part: Part, at: ByteSpan)
    requires
        is_both(part),
        stands_off(part, at),
        forall|other: ByteSpan| #[trigger] q.totals.contains_key(other) ==> other == at,
        l.outcomes.has("n"@),
        !l.outcomes.has("e"@),
        !holds_enum(l, "n"@),
        input_of(l, "e"@) matches Some(i) && none_optional(l, i),
        forall|name: Text| (#[trigger] input_of(l, name)) is Some ==> name == "e"@,
        held(q, "n"@) is Int,
        !q.typed.dom().contains("n"@),
        exists_named(q, "e"@),
    ensures
        test_ready(l, Ctx::Grouped, q, part, 0),
{
    lemma_names();
    let of = children(part);
    let (there, more) = (of[0], of[1]);
    assert(is_smaller_than(there, part));
    assert(is_smaller_than(more, part));
    assert(stands_off(there, at) && stands_off(more, at));
    lemma_there(l, q, there, "e"@, at);
    assert(!counts_rows(l, children(more)[0])) by {
        assert(is_variable(children(more)[0], "n"@));
        assert(counted_input(l, "n"@) is None);
    }
    lemma_over(l, q, more, at);
    assert(ready(l, Ctx::Grouped, q, part, 0));
}

// ---- One group
/// What the variables hold after the line of the count.
pub(super) proof fn lemma_held_first(ctx: Pages, g: Group, totals: Map<ByteSpan, Value>)
    requires
        ctx.query.outcome@.len() >= 1,
        assigned(ctx.query.outcome@[0]) is Some,
        name_in(ctx.query.outcome@[0]) == "n"@,
        part_in(ctx.query.outcome@[0]).is matches Kind::Call(call) && call.name@ == "count"@,
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
    ensures
        ({
            let q = asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1);
            &&& held(q, "n"@) is Int
            &&& q.totals == totals
            &&& q.typed == first_of(g).held.typed
            &&& q.counts == group_asked(ctx, g, totals).counts
            &&& forall|at: ByteSpan| #[trigger]
                totals.contains_key(at) ==> at == part_in(ctx.query.outcome@[0]).at
        }),
{
    let lines = ctx.query.outcome@;
    let q = group_asked(ctx, g, totals);
    let now = lines.take(1);
    assert(now.last() == lines[0]);
    assert(now.drop_last() =~= lines.take(0));
    assert(lines.take(0) =~= Seq::empty());
    let of = part_in(lines[0]);
    assert(assigned(lines[0])->0 == (name_in(lines[0]), of));
    assert(totals.contains_key(of.at));
    assert(totals[of.at] is Int) by {
        reveal_strlit("count");
        reveal_strlit("window.first");
        reveal_strlit("window.last");
        assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
    }
    assert(value(asked_at(q, lines, 0), of, 0) == totals[of.at]);
}

/// What the variables hold after each line, where the count is `n`.
proof fn lemma_held(ctx: Pages, g: Group, totals: Map<ByteSpan, Value>, k: int)
    requires
        is_rule(ctx.query),
        1 <= k <= 3,
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
    ensures
        ({
            let q = asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, k);
            &&& held(q, "n"@) is Int
            &&& q.totals == totals
            &&& q.typed == first_of(g).held.typed
            &&& forall|at: ByteSpan| #[trigger]
                totals.contains_key(at) ==> at == part_in(ctx.query.outcome@[0]).at
        }),
    decreases k,
{
    let lines = ctx.query.outcome@;
    let now = lines.take(k);
    assert(now.last() == lines[k - 1]);
    assert(now.drop_last() =~= lines.take(k - 1));
    lemma_names();
    assert(assigned(lines[k - 1]) is Some);
    if k == 1 {
        lemma_held_first(ctx, g, totals);
    } else {
        lemma_held(ctx, g, totals, k - 1);
        assert(name_in(lines[k - 1]) != "n"@) by {
            assert(k - 1 == 1 || k - 1 == 2);
        }
    }
}

/// The count is the same before the lines of the sums and after them.
proof fn lemma_held_same(ctx: Pages, g: Group, totals: Map<ByteSpan, Value>, j: int, k: int)
    requires
        is_rule(ctx.query),
        1 <= j <= k <= 3,
    ensures
        ({
            let (q, lines) = (group_asked(ctx, g, totals), ctx.query.outcome@);
            held(asked_at(q, lines, k), "n"@) == held(asked_at(q, lines, j), "n"@)
        }),
    decreases k,
{
    if j < k {
        let lines = ctx.query.outcome@;
        let now = lines.take(k);
        assert(now.last() == lines[k - 1]);
        assert(now.drop_last() =~= lines.take(k - 1));
        lemma_names();
        assert(k - 1 == 1 || k - 1 == 2);
        lemma_held_same(ctx, g, totals, j, k - 1);
    }
}

/// The two sums can be asked after the count, each before the other and after it.
#[verifier::spinoff_prover]
proof fn lemma_sums(steps: Steps, ctx: Pages, g: Group, totals: Map<ByteSpan, Value>)
    requires
        is_rule(ctx.query),
        is_lowered(steps),
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
    ensures
        lines_asked(steps, ctx.query.outcome@, 1, Ctx::Grouped, group_asked(ctx, g, totals)),
        stand_apart(steps, ctx.query.outcome@, 1, group_asked(ctx, g, totals)),
{
    hide(ready);
    hide(value);
    hide(totals_allowed);
    hide(countable);
    hide(group_asked);
    hide(asked_at);
    let lines = ctx.query.outcome@;
    let place = part_in(lines[0]).at;
    let q = group_asked(ctx, g, totals);
    lemma_names();
    assert forall|j: int, k: int| 1 <= j <= k < 3 implies {
        let of = part_in(lines[k]);
        &&& ready(steps.at[k], Ctx::Grouped, #[trigger] asked_at(q, lines, j), of, 0)
        &&& value(asked_at(q, lines, j), of, 0) == value(#[trigger] asked_at(q, lines, k), of, 0)
        &&& one(value(asked_at(q, lines, j), of, 0)) == value(asked_at(q, lines, j), of, 0)
    } by {
        assert(k == 1 || k == 2);
        let of = part_in(lines[k]);
        assert(steps.at[k].outcomes.has("n"@));
        lemma_held(ctx, g, totals, j);
        lemma_held(ctx, g, totals, k);
        lemma_held_same(ctx, g, totals, j, k);
        lemma_sum(steps.at[k], asked_at(q, lines, j), of, k, place);
        lemma_sum(steps.at[k], asked_at(q, lines, k), of, k, place);
    }
    assert forall|k: int| 1 <= k < lines.len() implies {
        let (x, of) = assigned(#[trigger] lines[k])->0;
        let before = asked_at(q, lines, k);
        &&& ready(steps.at[k], Ctx::Grouped, before, of, 0)
        &&& is_flat(x)
        &&& one(value(before, of, 0)) == value(before, of, 0)
    } by {
        assert(k == 1 || k == 2);
        let of = part_in(lines[k]);
        assert(ready(steps.at[k], Ctx::Grouped, asked_at(q, lines, k), of, 0));
        assert(name_in(lines[k]) == "a"@ || name_in(lines[k]) == "b"@);
    }
}

/// The condition can be asked after the three lines.
#[verifier::spinoff_prover]
proof fn lemma_condition(steps: Steps, ctx: Pages, g: Group, totals: Map<ByteSpan, Value>)
    requires
        is_rule(ctx.query),
        is_lowered(steps),
        is_plain(ctx, g),
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
    ensures
        lines_ready(
            steps.at[3],
            Ctx::Grouped,
            asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 3),
            ctx.query.condition@,
        ),
{
    hide(test_ready);
    hide(totals_allowed);
    hide(countable);
    hide(count_of);
    let q = group_asked(ctx, g, totals);
    let end = asked_at(q, ctx.query.outcome@, 3);
    lemma_held(ctx, g, totals, 3);
    lemma_counts(ctx, g, countable(ctx.query), "e"@);
    assert(end.counts == q.counts);
    assert(exists_named(end, "e"@));
    assert(steps.at[3].outcomes.has("n"@));
    if let Says::Part(part) = ctx.query.condition@[0].says {
        lemma_both(steps.at[3], end, part, part_in(ctx.query.outcome@[0]).at);
    }
}

/// The world is the pages' after a line as before it, whatever the aggregates are.
pub(super) proof fn lemma_env(
    l: Lowering,
    ctx: Pages,
    w: World,
    g: Group,
    totals: Map<ByteSpan, Value>,
)
    requires
        env_fits(l, group_asked(ctx, g, Map::empty()), w),
    ensures
        env_fits(l, asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1), w),
{
    let bare = group_asked(ctx, g, Map::empty());
    let now = asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1);
    assert(now == Asked { held: now.held, totals, ..bare });
    assert forall|v: Text| #[trigger]
        super::meaning::fields::seen(now, v) == super::meaning::fields::seen(bare, v) by {}
}

/// Whether what stands above the `group` can be asked with these values of the aggregates.
spec fn asks_with(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
    totals: Map<ByteSpan, Value>,
) -> bool {
    let (q, lines) = (group_asked(ctx, g, totals), ctx.query.outcome@);
    &&& lines_asked(steps, lines, 1, Ctx::Grouped, q)
    &&& env_fits(l, asked_at(q, lines, 1), w)
    &&& lines_ready(steps.at[3], Ctx::Grouped, asked_at(q, lines, 3), ctx.query.condition@)
    &&& told_apart(
        w,
        sets_of(steps.made[3].after),
        at,
        row,
        values_by(asked_at(q, lines, 1), told_from(lines, 1)),
    )
}

/// What each of the lines, the condition and the world ask of a plain group.
#[verifier::spinoff_prover]
proof fn lemma_premises(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
    totals: Map<ByteSpan, Value>,
)
    requires
        is_rule(ctx.query),
        ctx.query.outcome@.len() == 3,
        in_turn(ctx.query.outcome@, 1),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[3], l),
        is_lowered(steps),
        is_plain(ctx, g),
        env_fits(l, group_asked(ctx, g, Map::empty()), w),
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
        has_asked(l, asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1), row),
    ensures
        lines_asked(steps, ctx.query.outcome@, 1, Ctx::Grouped, group_asked(ctx, g, totals)),
        stand_apart(steps, ctx.query.outcome@, 1, group_asked(ctx, g, totals)),
        env_fits(l, asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1), w),
        lines_ready(
            steps.at[3],
            Ctx::Grouped,
            asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 3),
            ctx.query.condition@,
        ),
{
    hide(is_rule);
    hide(lines_asked);
    hide(lines_ready);
    hide(stand_apart);
    hide(has_asked);
    hide(env_fits);
    hide(is_plain);
    hide(is_lowered);
    hide(totals_allowed);
    hide(group_asked);
    hide(asked_at);
    lemma_sums(steps, ctx, g, totals);
    lemma_condition(steps, ctx, g, totals);
    lemma_env(l, ctx, w, g, totals);
}

/// And with them each sum has its value before the other.
#[verifier::spinoff_prover]
proof fn lemma_asks_with(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
    totals: Map<ByteSpan, Value>,
)
    requires
        is_rule(ctx.query),
        ctx.query.outcome@.len() == 3,
        in_turn(ctx.query.outcome@, 1),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[3], l),
        is_lowered(steps),
        is_plain(ctx, g),
        env_fits(l, group_asked(ctx, g, Map::empty()), w),
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
        has_asked(l, asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1), row),
    ensures
        asks_with(steps, l, ctx, w, at, g, row, totals),
{
    hide(lines_asked);
    hide(lines_ready);
    hide(stand_apart);
    hide(comes_before);
    hide(has_asked);
    hide(env_fits);
    hide(is_plain);
    hide(is_lowered);
    hide(told_apart);
    hide(totals_allowed);
    lemma_premises(steps, l, ctx, w, at, g, row, totals);
    let q = group_asked(ctx, g, totals);
    lemma_told_apart(steps, ctx.query.outcome@, true, 1, l, q, w, at, row);
}

/// What stands above the `group` can be asked of a row of a plain group.
#[verifier::spinoff_prover]
proof fn lemma_can_ask(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    g: Group,
    row: Record,
)
    requires
        is_rule(ctx.query),
        ctx.query.outcome@.len() == 3,
        in_turn(ctx.query.outcome@, 1),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[3], l),
        is_lowered(steps),
        is_plain(ctx, g),
        env_fits(l, group_asked(ctx, g, Map::empty()), w),
    ensures
        can_ask(steps, l, ctx, 1, w, at, g, row),
{
    hide(lines_asked);
    hide(lines_ready);
    hide(comes_before);
    hide(has_asked);
    hide(env_fits);
    hide(is_plain);
    hide(is_lowered);
    hide(told_apart);
    hide(totals_allowed);
    assert forall|totals: Map<ByteSpan, Value>| #[trigger]
        are_totals(l, ctx, 1, g, row, totals) implies asks_with(
        steps,
        l,
        ctx,
        w,
        at,
        g,
        row,
        totals,
    ) by {
        lemma_asks_with(steps, l, ctx, w, at, g, row, totals);
    }
}

/// The row of a group with a text of `match` and one id for each row shows what is asked of it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_steady_of(
    l: Lowering,
    ctx: Pages,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    g: Group,
    t: Tuple,
)
    requires
        match_by(ctx.query).len() == 1,
        ctx.query.outcome@.len() >= 1,
        assigned(ctx.query.outcome@[0]) is Some,
        part_in(ctx.query.outcome@[0]).is matches Kind::Call(call) && call.name@ == "count"@
            && are_single(asked_values(ctx, g.members, call)),
        g.values.len() == 1 && g.values[0] is Str,
        is_named(l, ctx, ctx.query.outcome@, 1, names, aggs, aims),
        shows_group(ctx, names, aggs, aims, g, t),
    ensures
        is_steady(l, ctx, ctx.query.outcome@, 1, g, t.row),
{
    let lines = ctx.query.outcome@;
    let (shown, said) = choose|shown: Seq<Value>, said: Seq<Value>|
        #![trigger shown.len(), said.len()]
        shows_key(ctx, shown, g) && said.len() == aggs.len() && (forall|k: int|
            0 <= k < aggs.len() ==> is_told(ctx, g.members, aims[k], #[trigger] said[k])) && t.row
            == over(
            keys_shown(names, shown),
            Seq::new(aggs.len(), |k: int| (aggs[k].name, said[k])),
        );
    lemma_row_columns(names, aggs, shown, said, t.row);
    lemma_shown_as(g.values[0]);
    let (x, of) = assigned(lines[0])->0;
    let call = match of.is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    };
    reveal_strlit("count");
    reveal_strlit("window.first");
    reveal_strlit("window.last");
    assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
    assert(values_fit(ctx, g.members, call));
    assert(aggs[0].name == x && aims[0] == Aim::Total(call));
    assert(is_told(ctx, g.members, aims[0], said[0]));
    assert(said[0] is Int);
    assert(value_at(t.row, aggs[0].name) == said[0]);
}

/// The row of a plain group shows what is asked of it.
#[verifier::spinoff_prover]
proof fn lemma_steady(
    l: Lowering,
    ctx: Pages,
    names: Seq<Text>,
    aggs: Seq<means::Aggregate>,
    aims: Seq<Aim>,
    g: Group,
    t: Tuple,
)
    requires
        is_rule(ctx.query),
        is_plain(ctx, g),
        is_named(l, ctx, ctx.query.outcome@, 1, names, aggs, aims),
        shows_group(ctx, names, aggs, aims, g, t),
    ensures
        is_steady(l, ctx, ctx.query.outcome@, 1, g, t.row),
{
    lemma_steady_of(l, ctx, names, aggs, aims, g, t);
}

/// The premises about what is asked of the groups are met by the rule, wherever its groups are
/// plain.
pub(super) proof fn lemma_rule_met(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    names: Seq<Text>,
    aims: Seq<Aim>,
)
    requires
        is_rule(ctx.query),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[3], l),
        is_lowered(steps),
        forall|span: Option<Span>, g: Group| #[trigger]
            pages(ctx, windows, members, span).contains(g) ==> is_plain(ctx, g) && env_fits(
                l,
                group_asked(ctx, g, Map::empty()),
                w,
            ),
    ensures
        groups_ask(steps, l, ctx, 1, w, at, windows, members, names, aims),
{
    hide(is_rule);
    hide(is_plain);
    hide(is_lowered);
    hide(is_steady);
    hide(can_ask);
    hide(shows_group);
    hide(env_fits);
    hide(steps_through);
    hide(comes_before);
    hide(proved_in);
    assert forall|span: Option<Span>, g: Group, aggs: Seq<means::Aggregate>, t: Tuple| #[trigger]
        pages(ctx, windows, members, span).contains(g) && #[trigger] shows_group(
            ctx,
            names,
            aggs,
            aims,
            g,
            t,
        ) && is_named(l, ctx, ctx.query.outcome@, 1, names, aggs, aims) implies is_steady(
        l,
        ctx,
        ctx.query.outcome@,
        1,
        g,
        t.row,
    ) && can_ask(steps, l, ctx, 1, w, at, g, t.row) by {
        lemma_steady(l, ctx, names, aggs, aims, g, t);
        assert(ctx.query.outcome@.len() == 3) by {
            reveal(is_rule);
        }
        lemma_can_ask(steps, l, ctx, w, at, g, t.row);
    }
}

} // verus!
