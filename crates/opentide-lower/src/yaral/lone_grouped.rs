//! What stands above the `group` of a rule of one event variable can be asked of its groups.
//!
//! The rule is one of `yaral::lone_fed` ([`rule_of_one`]) that counts a field of its event, as in
//! `yaral::rule_met` ([`is_rule`]):
//!
//! ```text
//! match:     $ip over 5m
//! outcome:   $n = count($e.metadata.id)
//!            $a = $n + 1
//!            $b = $n + 2
//! condition: $e and $n > 3
//! ```
//!
//! What is proved ([`lemma_lone_grouped`]): `ruled::is_grouped`, whatever the code made of the rule
//! (`tied::are_tied`), where each event of the run has one address that is a text and one value of
//! the field that is counted ([`rows_told`]), and where each window ends at a time that fits. So
//! with `lone_fed::lemma_lone_fed` the events of such a run give the rule all that
//! `ruled::is_fed_so` asks.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_yaral::reading::{Kind, Part, Path, Query, Window as Matched};
use vstd::prelude::*;

use super::aggs_read::asked_values;
use super::columns::{none_optional, reads_column};
use super::counts::lemma_event_of;
use super::entire::rows_of_members;
use super::expr::ready;
use super::fits::{input_of, located, reader_path, rooted, stands_here, unstripped};
use super::found_groups::groups_ask;
use super::group_row::{env_fits, in_turn, lemma_before_on, lemma_steps_before};
use super::grouped::{members_at, pages};
use super::grouping::names_of;
use super::kinds::holds_enum;
use super::laid_right::lemma_own_read;
use super::lines::{Steps, assigned, line_makes, steps_through};
use super::lone_fed::{lemma_lowerings, lemma_one_input, lone_asked};
use super::meaning::asked::{From, Root};
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::after::{first_of, group_asked};
use super::meaning::stages::conditions::{count_of, rows_met};
use super::meaning::stages::events::{Bound, Ctx as Pages, Member, asked_of};
use super::meaning::stages::groups::{
    Group, GroupKey, Span, grouped, key_of, match_values, with_member,
};
use super::meaning::stages::outcomes::{argument, counted};
use super::meaning::stages::reads::{match_by, reached_by, table_var, uses, variables};
use super::members::member_of;
use super::ordinary::Made as Lines;
use super::ordinary::{is_choice, only};
use super::relaid::{is_own, path_plain};
use super::row_keys::is_of;
use super::rule_met::{is_lowered, is_plain, is_rule, lemma_rule_met};
use super::ruled::{Given, Grouped, ends_fit, is_grouped, one_fits, own_of};
use super::shown::{name_in, part_in};
use super::spelled::walked;
use super::started::lines_assign;
use super::stood::{all_given, lemma_field_worth};
use super::tied::{are_tied, lemma_tied_grown};
use super::totalled::{aims_of, arguments_ready, call_in};
use super::totals::are_single;
use super::whole::{Joining, Made, Whole};
use super::{Ctx, Lowering};

verus! {

// ---- The rule
/// Whether the first line of `outcome` counts this field of `$e`, one that has a column of its own.
pub(super) open spec fn counts_field(query: Query, id: Path) -> bool {
    &&& part_in(query.outcome@[0]).is matches Kind::Call(call) && call.args@.len() == 1 && (
    call.args@[0].value matches Some(arg) && arg.is == Kind::Field(id))
    &&& id.of@ == "e"@
    &&& path_plain(id)
}

/// Whether an event has what the rule groups it by and counts of it: an address that is a text, and
/// one value of the field. No line of `events` gives `$n` a value.
pub(super) open spec fn row_told(ctx: Pages, m: Member, id: Path) -> bool {
    let (q, x) = (asked_of(ctx, m), field_value(asked_of(ctx, m), id));
    &&& m.held.values.contains_key("ip"@) && m.held.values["ip"@] is Str
    &&& !m.held.typed.dom().contains("n"@)
    &&& !(x is Missing) && one(x) == x
    &&& own_column(From::Events, steps_of(id)) matches Some(name) ==> !(looked(
        record(seen(q, "e"@)),
        name,
    ) is Missing)
}

/// Whether each event that the lines read has.
pub(super) open spec fn rows_told(ctx: Pages, id: Path) -> bool {
    forall|b: Bound| #[trigger]
        is_choice(ctx, only("e"@, b)) && all_given(ctx, only("e"@, b)) ==> row_told(
            ctx,
            member_of(ctx, only("e"@, b)),
            id,
        )
}

/// Whether a member is such an event.
pub(super) open spec fn member_told(ctx: Pages, m: Member, id: Path) -> bool {
    &&& exists|b: Bound| m == #[trigger] member_of(ctx, only("e"@, b))
    &&& row_told(ctx, m, id)
}

// ---- The rows of a group
/// Whether a group is of some of these members, and has the values of `match` of its first.
pub(super) open spec fn is_from(ctx: Pages, g: Group, members: Seq<Member>) -> bool {
    &&& g.members.len() > 0
    &&& forall|i: int| 0 <= i < g.members.len() ==> members.contains(#[trigger] g.members[i])
    &&& match_values(ctx, g.members[0]) == Some(g.values)
}

proof fn lemma_added_from(
    ctx: Pages,
    groups: Seq<Group>,
    key: GroupKey,
    values: Seq<Value>,
    m: Member,
    members: Seq<Member>,
)
    requires
        forall|h: int| 0 <= h < groups.len() ==> is_from(ctx, #[trigger] groups[h], members),
        members.contains(m),
        match_values(ctx, m) == Some(values),
    ensures
        forall|h: int|
            0 <= h < with_member(groups, key, values, m).len() ==> is_from(
                ctx,
                #[trigger] with_member(groups, key, values, m)[h],
                members,
            ),
    decreases groups.len(),
{
    let all = with_member(groups, key, values, m);
    if groups.len() > 0 {
        let (rest, last) = (groups.drop_last(), groups[groups.len() - 1]);
        assert(is_from(ctx, last, members));
        assert forall|h: int| 0 <= h < rest.len() implies is_from(
            ctx,
            #[trigger] rest[h],
            members,
        ) by {
            assert(is_from(ctx, groups[h], members));
        }
        if last.key != key {
            lemma_added_from(ctx, rest, key, values, m, members);
            let less = with_member(rest, key, values, m);
            assert forall|h: int| 0 <= h < all.len() implies is_from(
                ctx,
                #[trigger] all[h],
                members,
            ) by {
                if h < less.len() {
                    assert(all[h] == less[h]);
                }
            }
        } else {
            assert forall|h: int| 0 <= h < all.len() implies is_from(
                ctx,
                #[trigger] all[h],
                members,
            ) by {
                if h < rest.len() {
                    assert(all[h] == rest[h]);
                }
            }
        }
    }
}

/// Each group that the pages make of some rows is of them.
pub(super) proof fn lemma_grouped_from(
    ctx: Pages,
    span: Option<Span>,
    some: Seq<Member>,
    members: Seq<Member>,
)
    requires
        match_by(ctx.query).len() > 0,
        forall|i: int| 0 <= i < some.len() ==> members.contains(#[trigger] some[i]),
    ensures
        forall|h: int|
            0 <= h < grouped(ctx, span, some).len() ==> is_from(
                ctx,
                #[trigger] grouped(ctx, span, some)[h],
                members,
            ),
    decreases some.len(),
{
    if some.len() > 0 {
        assert forall|i: int| 0 <= i < some.drop_last().len() implies members.contains(
            #[trigger] some.drop_last()[i],
        ) by {
            assert(some[i] == some.drop_last()[i]);
        }
        lemma_grouped_from(ctx, span, some.drop_last(), members);
        assert(members.contains(some[some.len() - 1]));
        if let Some((key, values)) = key_of(ctx, span, some.last()) {
            lemma_added_from(
                ctx,
                grouped(ctx, span, some.drop_last()),
                key,
                values,
                some.last(),
                members,
            );
        }
    }
}

/// The rows of a window are some of all.
pub(super) proof fn lemma_at_from(
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    n: nat,
    span: Option<Span>,
)
    requires
        n <= members.len(),
    ensures
        forall|i: int|
            0 <= i < members_at(windows, members, n, span).len() ==> members.contains(
                #[trigger] members_at(windows, members, n, span)[i],
            ),
    decreases n,
{
    if n > 0 {
        lemma_at_from(windows, members, (n - 1) as nat, span);
        let (before, all) = (
            members_at(windows, members, (n - 1) as nat, span),
            members_at(windows, members, n, span),
        );
        assert(members.contains(members[n - 1]));
        assert forall|i: int| 0 <= i < all.len() implies members.contains(#[trigger] all[i]) by {
            if i < before.len() {
                assert(all[i] == before[i]);
            }
        }
    }
}

/// Rows with an event of a variable have at least one.
pub(super) proof fn lemma_some_met(members: Seq<Member>, v: Text)
    requires
        members.len() > 0,
        members[0].picks.contains_key(v),
    ensures
        rows_met(members, v).len() > 0,
    decreases members.len(),
{
    let m = members.last();
    if members.len() == 1 {
        assert(members[0] == m);
        assert(rows_met(members, v).contains(m.picks[v].row));
    } else {
        lemma_some_met(members.drop_last(), v);
        let before = rows_met(members.drop_last(), v);
        let some = before.choose();
        assert(before.contains(some)) by {
            if forall|x: nat| !before.contains(x) {
                assert(before =~= Set::empty());
            }
        }
        assert(rows_met(members, v).contains(some));
    }
}

/// The value that the count reads of a row.
pub(super) proof fn lemma_counted_value(ctx: Pages, m: Member, id: Path, arg: Part)
    requires
        arg.is == Kind::Field(id),
        path_plain(id),
    ensures
        super::meaning::value(asked_of(ctx, m), arg, 0) == field_value(asked_of(ctx, m), id),
{
    lemma_field_worth(asked_of(ctx, m), arg, id, 0);
}

/// A group of such events is plain (`rule_met::is_plain`).
#[verifier::spinoff_prover]
proof fn lemma_plain_group(ctx: Pages, g: Group, members: Seq<Member>, id: Path)
    requires
        is_rule(ctx.query),
        counts_field(ctx.query, id),
        !ctx.base.search,
        forall|u: Text| #[trigger] variables(ctx.query).contains(u) <==> u == "e"@,
        is_from(ctx, g, members),
        forall|i: int| 0 <= i < members.len() ==> member_told(ctx, #[trigger] members[i], id),
    ensures
        is_plain(ctx, g),
{
    let first = g.members[0];
    assert forall|i: int| 0 <= i < g.members.len() implies member_told(
        ctx,
        #[trigger] g.members[i],
        id,
    ) by {
        let k = choose|k: int| 0 <= k < members.len() && members[k] == g.members[i];
        assert(member_told(ctx, members[k], id));
    }
    assert(member_told(ctx, first, id));
    let by = match_by(ctx.query);
    let found = Seq::new(
        by.len(),
        |i: int| super::meaning::stages::groups::match_value(ctx, first, by[i]),
    );
    assert(found[0] is Some);
    assert(g.values =~= found.map_values(|v: Option<Value>| v->Some_0));
    assert(g.values[0] is Str);
    assert(count_of(ctx, g.members, "e"@) > 0) by {
        lemma_some_met(g.members, "e"@);
        assert(table_var("e"@)[0] == '%');
        assert(table_var("e"@) != "e"@) by {
            reveal_strlit("e");
        }
    }
    let call = match part_in(ctx.query.outcome@[0]).is {
        Kind::Call(call) => call,
        _ => arbitrary(),
    };
    let arg = call.args@[0].value->Some_0;
    assert(argument(call, 0) == Some(arg));
    let good = |m: Member| counted(ctx, m, arg);
    let kept = g.members.filter(good);
    let xs = asked_values(ctx, g.members, call);
    assert(call.name@ != "window.avg"@) by {
        reveal_strlit("count");
        reveal_strlit("window.avg");
        assert("count"@.len() != "window.avg"@.len());
    }
    assert(are_single(xs)) by {
        assert forall|i: int| 0 <= i < xs.len() implies !((#[trigger] xs[i]) is Missing) && one(
            xs[i],
        ) == xs[i] by {
            let m = kept[i];
            g.members.lemma_filter_contains_rev(good, m);
            lemma_counted_value(ctx, m, id, arg);
        }
    }
}

// ---- What the lowering and the run have of a group
/// The world answers what is asked of a group of such events.
#[verifier::spinoff_prover]
proof fn lemma_group_env(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: super::spans::Lie,
    g: Group,
    members: Seq<Member>,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, "e"@, lie, join.l, made.window->0),
        match_by(ctx.query).len() > 0,
        is_from(ctx, g, members),
        forall|i: int|
            0 <= i < members.len() ==> exists|b: Bound| #[trigger]
                members[i] == #[trigger] member_of(ctx, only("e"@, b)),
    ensures
        env_fits(made.last, group_asked(ctx, g, Map::empty()), w),
{
    let (q, first, v) = (group_asked(ctx, g, Map::empty()), first_of(g), "e"@);
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_one_input(ctx.query, lines, join, v);
    lemma_tied_grown(of, made, ctx.query, steps, parts, lines, join);
    assert(members.contains(g.members[0]));
    let k = choose|k: int| 0 <= k < members.len() && members[k] == first;
    assert(first.groups == Map::<Seq<Text>, nat>::empty());
    lemma_event_of(ctx, variables(ctx.query), first.picks, v);
    assert(seen(q, v).from == super::meaning::stages::events::source_of(ctx, v));
    let (last, end) = (made.last, join.l);
    assert(super::fits::widens(last, end));
    assert forall|i: int| 0 <= i < last.inputs@.len() implies super::fits::comes_from(
        (#[trigger] last.inputs@[i]).source,
        seen(q, last.inputs@[i].var@).from,
    ) by {
        assert(super::fits::input_grows(last.inputs@[i], end.inputs@[i]));
    }
}

/// The lowering has of the rule what its lines leave (`rule_met::is_lowered`).
#[verifier::spinoff_prover]
proof fn lemma_lone_lowered(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: super::spans::Lie,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        lone_asked(ctx, asked, w, "e"@, lie, join.l, made.window->0),
        is_rule(ctx.query),
    ensures
        is_lowered(steps),
        input_of(made.first, "e"@) == Some(0int),
        none_optional(made.first, 0),
        made.first.inputs@.len() == 1,
        made.first.inputs@[0].source is Events,
        !made.first.search,
{
    let (query, v, n) = (ctx.query, "e"@, ctx.query.outcome@.len() as int);
    let (first, last, end) = (made.first, made.last, join.l);
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    lemma_one_input(query, lines, join, v);
    lemma_lowerings(of, made, steps, parts, lines, join, ctx, w, v);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    reveal_strlit("e");
    reveal_strlit("n");
    reveal_strlit("a");
    reveal_strlit("b");
    assert("e"@[0] == 'e' && "n"@[0] == 'n' && "a"@[0] == 'a' && "b"@[0] == 'b');
    assert(super::fits::input_grows(first.inputs@[0], last.inputs@[0]));
    assert(super::fits::input_grows(last.inputs@[0], end.inputs@[0]));
    reveal_with_fuel(super::fits::input_from, 2);
    assert(super::started::gives_name(query.outcome@[0], "n"@));
    assert(last.outcomes.has("n"@));
    assert(!last.outcomes.has(v)) by {
        if lines_assign(query.outcome@, v) {
            let i = choose|i: int|
                0 <= i < query.outcome@.len() && super::started::line_assigns(
                    #[trigger] query.outcome@[i],
                    v,
                );
            assert(i == 0 || i == 1 || i == 2);
        }
    }
    assert(end.placeholders.at("n"@) is None) by {
        if end.placeholders.at("n"@) is Some {
            let i = choose|i: int| #[trigger] super::stood::defines(query, i, "n"@);
            assert(lines_assign(query.outcome@, "n"@)) by {
                assert(super::started::line_assigns(query.outcome@[0], "n"@));
            }
        }
    }
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, 3);
    assert forall|k: int| 0 <= k <= 3 implies (#[trigger] steps.at[k]).outcomes.has("n"@) by {
        lemma_steps_before(steps, query.outcome@, made.by, made.grouped, k, 3);
    }
    let at = steps.at[3];
    assert(super::fits::input_grows(first.inputs@[0], at.inputs@[0]));
    assert(!holds_enum(at, "n"@)) by {
        let (a, b, c) = (steps.mid[0], steps.mid[1], steps.mid[2]);
        assert(line_makes(
            steps.at[0],
            a,
            steps.at[1],
            steps.made[0],
            steps.made[1],
            query.outcome@[0],
            made.by,
            made.grouped,
        ));
        assert(line_makes(
            steps.at[1],
            b,
            steps.at[2],
            steps.made[1],
            steps.made[2],
            query.outcome@[1],
            made.by,
            made.grouped,
        ));
        assert(line_makes(
            steps.at[2],
            c,
            steps.at[3],
            steps.made[2],
            steps.made[3],
            query.outcome@[2],
            made.by,
            made.grouped,
        ));
        reveal_strlit("count");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("window.first");
        reveal_strlit("window.last");
        assert("count"@.len() == 5 && "min"@.len() == 3 && "max"@.len() == 3
            && "window.first"@.len() == 12 && "window.last"@.len() == 11);
        let part = part_in(query.outcome@[0]);
        assert(super::kinds::source_of(part) == part);
        assert(!(steps.at[1].defined.at("n"@)->0 is Enum));
        assert(steps.at[2].defined.at("n"@) == steps.at[1].defined.at("n"@));
        assert(steps.at[3].defined.at("n"@) == steps.at[1].defined.at("n"@));
    }
    assert forall|name: Text| (#[trigger] input_of(at, name)) is Some implies name == v by {}
}

/// The field that is counted can be read on a row of the joined events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_field_ready(
    l: Lowering,
    ctx: Pages,
    m: Member,
    v: Text,
    i: int,
    id: Path,
    arg: Part,
)
    requires
        arg.is == Kind::Field(id),
        id.of@ == v,
        path_plain(id),
        input_of(l, v) == Some(i),
        0 <= i < l.inputs@.len(),
        l.inputs@[i].var@ == v,
        none_optional(l, i),
        l.inputs@[i].source is Events,
        !l.search,
        variables(ctx.query).contains(v),
        m.picks.contains_key(v),
        m.picks[v].row < super::meaning::stages::events::rows_of(ctx, v).len(),
        m.groups == Map::<Seq<Text>, nat>::empty(),
        ({
            let x = field_value(asked_of(ctx, m), id);
            !(x is Missing) && one(x) == x
        }),
        own_column(From::Events, steps_of(id)) matches Some(name) ==> !(looked(
            record(seen(asked_of(ctx, m), v)),
            name,
        ) is Missing),
    ensures
        ready(l, Ctx::Above, asked_of(ctx, m), arg, 1),
{
    let q = asked_of(ctx, m);
    let steps = steps_of(id);
    lemma_own_read(id);
    lemma_event_of(ctx, variables(ctx.query), m.picks, v);
    assert(seen(q, v).there);
    assert(super::meaning::fields::rootless(steps) == steps);
    assert(super::spelled::below_root(id.steps@) == id.steps@);
    assert(!super::fields::keyed(id.steps@)) by {
        assert forall|k: int| 0 <= k < id.steps@.len() implies !((
        #[trigger] id.steps@[k]) is Key) by {
            assert(steps[k] is Name);
        }
    }
    assert(rooted(l, id));
    assert(reader_path(id));
    assert(unstripped(l, id));
    assert(located(l, id) == Some((i, walked(Root::Udm, id.steps@).steps)));
    assert(stands_here(l, Ctx::Above, q, i));
    assert(reads_column(l, id, false, Ctx::Above, q));
}

/// Whether the row of `$e` is one of its source.
pub(super) open spec fn is_there_row(ctx: Pages, m: Member) -> bool {
    m.picks.contains_key("e"@) && m.picks["e"@].row < super::meaning::stages::events::rows_of(
        ctx,
        "e"@,
    ).len()
}

/// The count reads every row.
pub(super) proof fn lemma_arg_read(
    ctx: Pages,
    m: Member,
    call: opentide_yaral::reading::Call,
    v: Text,
    id: Path,
)
    requires
        call.name@ == "count"@,
        call.args@.len() == 1,
        call.args@[0].value matches Some(arg) && arg.is == Kind::Field(id),
        id.of@ == v,
        m.picks.contains_key(v),
    ensures
        super::grouped::is_read(ctx, m, call),
{
    let arg = call.args@[0].value->Some_0;
    reveal_strlit("count");
    reveal_strlit("window.avg");
    assert("count"@.len() != "window.avg"@.len());
    let read = reached_by(ctx.query, arg);
    let all = uses(arg, false).map_values(|u: super::meaning::stages::reads::Use| u.var);
    assert(all[0] == v);
    assert(all.contains(v));
    assert(read.contains(v));
}

// ---- The premises of the groups
/// What is asked of the groups of such a rule is so of those that the run gives it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_grouped(
    f: Given,
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    id: Path,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        made.by && made.grouped,
        lone_asked(ctx, asked, w, "e"@, f.lie, join.l, made.window->0),
        join.links.len() == 1,
        one_fits(f, ctx, w, at, made, lines, join),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> member_told(ctx, mem, id)
                && is_there_row(ctx, mem),
        is_rule(ctx.query),
        counts_field(ctx.query, id),
        ends_fit(ctx),
    ensures
        is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join),
{
    let own = own_of(f, ctx, lines, join);
    let query = ctx.query;
    lemma_lone_lowered(of, made, steps, parts, lines, join, ctx, asked, w, f.lie);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, 3);
    assert(in_turn(query.outcome@, 1)) by {
        assert forall|k: int| 0 <= k < 3 implies (assigned(
            #[trigger] query.outcome@[k],
        ) matches Some((_, part)) && (k < 1 <==> super::lines::is_bare(part))) by {
            assert(k == 0 || k == 1 || k == 2);
        }
    }
    assert(arguments_ready(steps, ctx, 1, own)) by {
        assert forall|row: Record, span: Option<Span>, mem: Member, k: int|
            #![trigger is_of(ctx, own, row, span, mem), steps.at[k]]
            is_of(ctx, own, row, span, mem) && 0 <= k < 1 implies {
            let call = call_in(query.outcome@, k);
            &&& ready(steps.at[k], Ctx::Above, asked_of(ctx, mem), argument(call, 0)->0, 1)
            &&& super::grouped::is_read(ctx, mem, call)
        } by {
            let call = call_in(query.outcome@, 0);
            assert(mem.groups == Map::<Seq<Text>, nat>::empty());
            reveal_with_fuel(super::fits::input_from, 2);
            assert(made.first.inputs@[0].var@ == "e"@);
            lemma_field_ready(made.first, ctx, mem, "e"@, 0, id, argument(call, 0)->0);
            lemma_arg_read(ctx, mem, call, "e"@, id);
        }
    }
    assert forall|by: Seq<(String, crate::form::Term)>|
        super::headed::groups_asked(steps, made.last, ctx, 1, w, at, by, own) by {
        assert forall|
            windows: Seq<Option<Span>>,
            members: Seq<Member>,
            rows: opentide_semantics::env::Table,
        | #[trigger]
            rows_of_members(ctx, own, windows, members, rows) implies groups_ask(
            steps,
            made.last,
            ctx,
            1,
            w,
            at,
            windows,
            members,
            names_of(by),
            aims_of(query.outcome@, 1),
        ) by {
            assert forall|i: int| 0 <= i < members.len() implies member_told(
                ctx,
                #[trigger] members[i],
                id,
            ) by {
                assert(own(windows[i])(rows[i], members[i]));
                assert(is_of(ctx, own, rows[i].row, windows[i], members[i]));
            }
            assert forall|span: Option<Span>, g: Group| #[trigger]
                pages(ctx, windows, members, span).contains(g) implies is_plain(ctx, g) && env_fits(
                made.last,
                group_asked(ctx, g, Map::empty()),
                w,
            ) by {
                let some = members_at(windows, members, members.len(), span);
                lemma_at_from(windows, members, members.len(), span);
                lemma_grouped_from(ctx, span, some, members);
                let h = choose|h: int|
                    0 <= h < grouped(ctx, span, some).len() && grouped(ctx, span, some)[h] == g;
                assert(is_from(ctx, g, members));
                lemma_plain_group(ctx, g, members, id);
                lemma_group_env(
                    of,
                    made,
                    steps,
                    parts,
                    lines,
                    join,
                    ctx,
                    asked,
                    w,
                    f.lie,
                    g,
                    members,
                );
            }
            lemma_rule_met(
                steps,
                made.last,
                ctx,
                w,
                at,
                windows,
                members,
                names_of(by),
                aims_of(query.outcome@, 1),
            );
        }
    }
}

} // verus!
