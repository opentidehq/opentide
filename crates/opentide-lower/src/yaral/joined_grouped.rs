//! What stands above the `group` of a rule of two event variables can be asked of its groups.
//!
//! The rule is that of `yaral::rule_asked` ([`is_rule_of_two`]):
//!
//! ```text
//! events:    $e1.principal.ip = $ip
//!            $e2.principal.ip = $ip
//!            $e1.metadata.event_type = "USER_LOGIN"
//! match:     $ip over 5m
//! outcome:   $n = count($e1.metadata.id)
//! condition: $e1 and $e2 and $n > 3
//! ```
//!
//! What is proved ([`lemma_joined_grouped`]): `ruled::is_grouped`, whatever the code made of the rule
//! (`tied::are_tied`), where the events of each joined row have one address that is a text and one
//! value of the field that is counted ([`member_told`]), and where each window ends at a time that
//! fits. `yaral::lone_grouped` says the same of a rule of one event.
//!
//! Not proved: the same of a query in which a part of `condition` stands where the count does
//! (not [`is_apart`]). No text is read so, but nothing that the lemma asks says it, and of such a
//! query the lines of `condition` cannot be asked once the count has its value.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_yaral::reading::{Kind, Part, Path, Query, Says, Window as Matched};
use vstd::prelude::*;

use super::aboved::{lemma_row_picks, rows_read};
use super::aggs_read::asked_values;
use super::chosen::{all_picks, lemma_picks_named};
use super::columns::none_optional;
use super::counts::lemma_event_of;
use super::entire::rows_of_members;
use super::exists::{counted_input, counts_rows};
use super::expr::{ready, test_ready};
use super::fits::{comes_from, input_grows, input_of, proved_in};
use super::found::{sets_of, values_by};
use super::found_groups::{are_totals, can_ask, groups_ask};
use super::group_row::{
    comes_before, env_fits, has_asked, in_turn, lemma_steps_before, lemma_told_apart, lines_asked,
    stand_apart, told_apart, told_from,
};
use super::grouped::{Aim, members_at, pages, shows_group};
use super::grouping::names_of;
use super::handing::lemma_all_assigned;
use super::joined_fed::joined_asked;
use super::kinds::holds_enum;
use super::lines::{Steps, asked_at, assigned, line_makes, steps_through};
use super::lone_grouped::{
    is_from, lemma_arg_read, lemma_at_from, lemma_counted_value, lemma_field_ready,
    lemma_grouped_from, lemma_some_met,
};
use super::meaning::asked::{Asked, From};
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::after::{first_of, group_asked};
use super::meaning::stages::conditions::{count_of, countable, may_lack};
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of, joined, rows_of, source_of};
use super::meaning::stages::groups::{Group, Span, grouped, keeps};
use super::meaning::stages::outcomes::{argument, counted};
use super::meaning::stages::reads::{from_of, match_by, table_var, variables};
use super::meaning::{exists_named, held};
use super::members::{member_of, options_of};
use super::ordinary::{Made as Lines, made_right};
use super::parts::children;
use super::read_vars::{lemma_names_variables, lists_plain};
use super::relaid::path_plain;
use super::row_keys::is_of;
use super::rule_asked::{is_rule_of_two, lemma_rule_denies, names_told, said};
use super::rule_met::{
    is_over, lemma_env, lemma_held_first, lemma_over, lemma_steady_of, lemma_there, stands_off,
};
use super::ruled::{Given, Grouped, ends_fit, is_grouped, own_of};
use super::shown::{
    is_named, is_steady, is_variable, lemma_counts, name_in, part_in, totals_allowed,
};
use super::sourced::{inputs_sourced, sources_plain};
use super::started::{are_found, has_var, lemma_input_from, lines_assign, names_input};
use super::stood::{defined, defines, line_at, plain_lines, plain_query};
use super::tied::{are_tied, lemma_tied_grown};
use super::totalled::{aims_of, arguments_ready, call_in};
use super::totals::are_single;
use super::whole::{Joining, Made, Whole};
use super::{Ctx, Lowering};

verus! {

// ---- What is asked
/// Whether a joined row has an event of each variable, one address that is a text, and one value of
/// the field that is counted. No line of `events` gives `$n` a value.
pub(super) open spec fn member_told(
    ctx: Pages,
    m: Member,
    a: Path,
    b: Path,
    id: Path,
    ip: Text,
) -> bool {
    let (q, x) = (asked_of(ctx, m), field_value(asked_of(ctx, m), id));
    &&& m == member_of(ctx, m.picks)
    &&& m.picks.contains_key(a.of@) && m.picks.contains_key(b.of@)
    &&& m.held.values.contains_key(ip) && m.held.values[ip] is Str
    &&& !m.held.typed.dom().contains("n"@)
    &&& !(x is Missing) && one(x) == x
    &&& own_column(From::Events, steps_of(id)) matches Some(name) ==> !(looked(
        record(seen(q, a.of@)),
        name,
    ) is Missing)
}

/// Whether no part of `condition` stands where the count does.
pub(super) open spec fn is_apart(query: Query) -> bool {
    stands_off(said(query.condition@[0]), part_in(query.outcome@[0]).at)
}

// ---- What the lowering has of the rule
/// Whether a variable has an input of events that no row lacks.
spec fn is_input(l: Lowering, v: Text) -> bool {
    input_of(l, v) matches Some(i) && 0 <= i < l.inputs@.len() && l.inputs@[i].var@ == v
        && l.inputs@[i].source is Events && none_optional(l, i)
}

/// Whether the two variables are the inputs.
spec fn are_two(l: Lowering, x: Text, y: Text) -> bool {
    &&& is_input(l, x) && is_input(l, y)
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> ((#[trigger] l.inputs@[i]).var@ == x || l.inputs@[i].var@ == y)
            && l.inputs@[i].source is Events && none_optional(l, i)
    &&& forall|name: Text| (#[trigger] input_of(l, name)) is Some ==> name == x || name == y
    &&& !l.search
}

/// A later lowering of the same query has the two inputs of the earlier one.
#[verifier::spinoff_prover]
proof fn lemma_two_kept(was: Lowering, is: Lowering, x: Text, y: Text)
    requires
        are_two(was, x, y),
        comes_before(was, is),
    ensures
        are_two(is, x, y),
{
    assert(is.optional == was.optional);
    assert(is.search == was.search);
    assert(is.inputs@.len() == was.inputs@.len());
    assert forall|i: int| 0 <= i < is.inputs@.len() implies (#[trigger] is.inputs@[i]).var@
        == was.inputs@[i].var@ && is.inputs@[i].source == was.inputs@[i].source by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
    assert forall|i: int| 0 <= i < is.inputs@.len() implies none_optional(is, i) by {
        assert(was.inputs@[i].var@ == x || was.inputs@[i].var@ == y);
        assert(none_optional(was, i));
    }
    assert forall|v: Text| (v == x || v == y) implies #[trigger] is_input(is, v) by {
        assert(is_input(was, v));
        let i = input_of(was, v)->0;
        assert(is.inputs@[i].var@ == v);
        lemma_input_from(is.inputs@, v, 0);
        let k = input_of(is, v)->0;
        assert(input_of(is, v) is Some);
        assert(is.inputs@[k].var@ == v);
    }
    assert forall|name: Text| (#[trigger] input_of(is, name)) is Some implies name == x || name
        == y by {
        lemma_input_from(is.inputs@, name, 0);
        let k = input_of(is, name)->0;
        assert(is.inputs@[k].var@ == name);
        assert(was.inputs@[k].var@ == x || was.inputs@[k].var@ == y);
    }
}

/// The lowering of the lines has the two variables as its inputs, both of events.
#[verifier::spinoff_prover]
proof fn lemma_two_inputs(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    x: Text,
    y: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        plain_query(ctx),
        lists_plain(ctx.query),
        ctx.query.matched@.len() <= 1,
        x != y,
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == x || v == y,
        source_of(ctx, x) is Events,
        source_of(ctx, y) is Events,
    ensures
        are_two(made.first, x, y),
{
    let query = ctx.query;
    let (first, last, end) = (made.first, made.last, join.l);
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    let had = lines.was.inputs@;
    assert(are_found(had, query));
    assert forall|v: Text| #[trigger] names_input(query, v) <==> v == x || v == y by {
        lemma_names_variables(query, v);
    }
    assert(names_input(query, x) && names_input(query, y));
    assert(has_var(had, x) && has_var(had, y));
    let i = choose|i: int| 0 <= i < had.len() && (#[trigger] had[i]).var@ == x;
    let j = choose|j: int| 0 <= j < had.len() && (#[trigger] had[j]).var@ == y;
    assert(had.len() > 1);
    assert(first.inputs@.len() == end.inputs@.len() && end.inputs@.len() == had.len()) by {
        assert(last.inputs@.len() == first.inputs@.len());
    }
    assert(inputs_sourced(query, end.inputs@)) by {
        assert(sources_plain(query));
    }
    assert forall|k: int| 0 <= k < first.inputs@.len() implies ((#[trigger] first.inputs@[k]).var@
        == x || first.inputs@[k].var@ == y) && first.inputs@[k].var@ == had[k].var@
        && first.inputs@[k].source is Events by {
        assert(input_grows(first.inputs@[k], last.inputs@[k]));
        assert(input_grows(last.inputs@[k], end.inputs@[k]));
        assert(end.inputs@[k].var == had[k].var);
        assert(names_input(query, had[k].var@));
        let v = end.inputs@[k].var@;
        assert(source_of(ctx, v) == from_of(query, Set::empty(), v));
        assert(comes_from(end.inputs@[k].source, from_of(query, Set::empty(), v)));
    }
    assert(!first.search) by {
        assert(!last.search);
    }
    assert(first.optional@ =~= Set::empty());
    assert forall|v: Text| (v == x || v == y) implies #[trigger] is_input(first, v) by {
        let k = if v == x {
            i
        } else {
            j
        };
        assert(first.inputs@[k].var@ == v);
        lemma_input_from(first.inputs@, v, 0);
        let h = input_of(first, v)->0;
        assert(input_of(first, v) is Some);
        assert(first.inputs@[h].var@ == v);
    }
    assert forall|name: Text| (#[trigger] input_of(first, name)) is Some implies name == x || name
        == y by {
        lemma_input_from(first.inputs@, name, 0);
        let h = input_of(first, name)->0;
        assert(first.inputs@[h].var@ == name);
    }
}

/// Whether the lowering has of the rule what its line leaves: the count is a column of the
/// groups, and the two variables are the inputs, which no row lacks.
spec fn is_lowered(steps: Steps, x: Text, y: Text) -> bool {
    let l = steps.at[1];
    &&& l.outcomes.has("n"@)
    &&& !l.outcomes.has(x) && !l.outcomes.has(y)
    &&& !holds_enum(l, "n"@)
    &&& are_two(l, x, y)
    &&& x != "n"@ && y != "n"@
}

/// `match` alone gives a placeholder here, so `$n` is none.
#[verifier::spinoff_prover]
proof fn lemma_no_placeholder(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        plain_lines(query),
        is_rule_of_two(query, a, b, login, id, ip),
        ip != "n"@,
    ensures
        join.l.placeholders.at("n"@) is None,
{
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    assert(join.l.placeholders == lines.mid.placeholders);
    if lines.mid.placeholders.at("n"@) is Some {
        reveal(made_right);
        lemma_all_assigned(
            lines.was,
            lines.mid,
            lines.is,
            query,
            lines.lines,
            lines.at,
            lines.used,
            lines.none,
            lines.had,
            lines.sides,
            lines.steps,
            lines.by,
            "n"@,
        );
        let i = choose|i: int| #[trigger] defines(query, i, "n"@);
        assert(i == 0 || i == 1 || i == 2);
        assert(defined(line_at(query, 2)) is None);
    }
}

/// The lowering has of the rule what its line leaves (`is_lowered`).
#[verifier::spinoff_prover]
proof fn lemma_joined_lowered(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        are_tied(of, made, query, steps, parts, lines, join),
        made.by && made.grouped,
        plain_lines(query),
        is_rule_of_two(query, a, b, login, id, ip),
        names_told(a, b, ip),
        are_two(made.first, a.of@, b.of@),
    ensures
        is_lowered(steps, a.of@, b.of@),
{
    let (x, y) = (a.of@, b.of@);
    let (first, last, at) = (made.first, made.last, steps.at[1]);
    let line = query.outcome@[0];
    assert(assigned(line) is Some && name_in(line) == "n"@);
    lemma_steps_before(steps, query.outcome@, made.by, made.grouped, 0, 1);
    lemma_two_kept(first, at, x, y);
    assert(comes_before(at, last));
    assert(at.outcomes == last.outcomes);
    assert(at.placeholders == last.placeholders);
    lemma_tied_grown(of, made, query, steps, parts, lines, join);
    assert(super::started::gives_name(line, "n"@));
    assert(last.outcomes.has("n"@));
    assert forall|v: Text| v == x || v == y implies !#[trigger] at.outcomes.has(v) by {
        if last.outcomes.has(v) {
            assert(lines_assign(query.outcome@, v));
            let i = choose|i: int|
                0 <= i < query.outcome@.len() && super::started::line_assigns(
                    #[trigger] query.outcome@[i],
                    v,
                );
            assert(i == 0);
        }
    }
    lemma_no_placeholder(of, made, steps, parts, lines, join, query, a, b, login, id, ip);
    assert(at.placeholders.at("n"@) is None) by {
        assert(last.placeholders == join.l.placeholders);
    }
    assert(!holds_enum(at, "n"@)) by {
        let mid = steps.mid[0];
        assert(line_makes(
            steps.at[0],
            mid,
            steps.at[1],
            steps.made[0],
            steps.made[1],
            query.outcome@[0],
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
        let part = part_in(line);
        assert(super::kinds::source_of(part) == part);
        assert(!(at.defined.at("n"@)->0 is Enum));
    }
}

// ---- The rows of a group
/// A joined row has a row of each variable's source, and no value of `group`.
#[verifier::spinoff_prover]
proof fn lemma_row_there(ctx: Pages, span: Option<Span>, m: Member, x: Text, y: Text)
    requires
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        x != y,
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == x || v == y,
        joined(ctx, keeps(ctx, span)).contains(m),
    ensures
        m.picks.contains_key(x) && m.picks[x].row < rows_of(ctx, x).len(),
        m.picks.contains_key(y) && m.picks[y].row < rows_of(ctx, y).len(),
        m.groups == Map::<Seq<Text>, nat>::empty(),
{
    let vars = seq![x, y];
    assert(vars[0] == x && vars[1] == y);
    assert(vars.no_duplicates());
    assert(vars.to_set() =~= variables(ctx.query).to_set()) by {
        assert forall|v: Text|
            vars.contains(v) <==> #[trigger] variables(ctx.query).contains(v) by {
            if vars.contains(v) {
                let i = choose|i: int| 0 <= i < vars.len() && vars[i] == v;
                assert(i == 0 || i == 1);
            }
        }
    }
    lemma_row_picks(ctx, vars, span, m);
    let keep = keeps(ctx, span);
    let every = all_picks(vars, options_of(ctx, keep));
    let k = choose|k: int| 0 <= k < every.len() && every[k] == m.picks;
    lemma_picks_named(vars, options_of(ctx, keep), k);
    assert forall|v: Text| v == x || v == y implies #[trigger] m.picks.contains_key(v)
        && m.picks[v].row < rows_of(ctx, v).len() by {
        assert(vars.contains(v));
        assert(options_of(ctx, keep)(v).contains(m.picks[v]));
        super::by_pivot::lemma_option_row(ctx, v, keep, m.picks[v]);
    }
    assert(m.picks.contains_key(x) && m.picks.contains_key(y));
}

/// Whether a group is plain: the address of its key is a text, it has an event of each variable,
/// and each row has one id to count.
spec fn is_plain(ctx: Pages, g: Group, x: Text, y: Text) -> bool {
    &&& g.values.len() == 1 && g.values[0] is Str
    &&& count_of(ctx, g.members, x) > 0 && count_of(ctx, g.members, y) > 0
    &&& part_in(ctx.query.outcome@[0]).is matches Kind::Call(call) && are_single(
        asked_values(ctx, g.members, call),
    )
    // `$n` is no variable of `events`.
    &&& !first_of(g).held.typed.dom().contains("n"@)
}

/// A group of rows with an event of a variable counts one at least.
#[verifier::spinoff_prover]
proof fn lemma_some_counted(ctx: Pages, members: Seq<Member>, v: Text)
    requires
        members.len() > 0,
        variables(ctx.query).contains(v),
        forall|u: Text| #[trigger]
            variables(ctx.query).contains(u) ==> members[0].picks.contains_key(u),
    ensures
        count_of(ctx, members, v) > 0,
{
    if variables(ctx.query).contains(table_var(v)) {
        lemma_some_met(members, table_var(v));
    } else {
        lemma_some_met(members, v);
    }
}

/// A group of such rows is plain (`is_plain`).
#[verifier::spinoff_prover]
proof fn lemma_joined_plain(
    ctx: Pages,
    g: Group,
    members: Seq<Member>,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        path_plain(id),
        !ctx.base.search,
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@,
        is_from(ctx, g, members),
        forall|i: int|
            0 <= i < members.len() ==> member_told(ctx, #[trigger] members[i], a, b, id, ip),
    ensures
        is_plain(ctx, g, a.of@, b.of@),
{
    let first = g.members[0];
    assert forall|i: int| 0 <= i < g.members.len() implies member_told(
        ctx,
        #[trigger] g.members[i],
        a,
        b,
        id,
        ip,
    ) by {
        let k = choose|k: int| 0 <= k < members.len() && members[k] == g.members[i];
        assert(member_told(ctx, members[k], a, b, id, ip));
    }
    assert(member_told(ctx, first, a, b, id, ip));
    let by = match_by(ctx.query);
    let found = Seq::new(
        by.len(),
        |i: int| super::meaning::stages::groups::match_value(ctx, first, by[i]),
    );
    assert(found[0] is Some);
    assert(g.values =~= found.map_values(|v: Option<Value>| v->Some_0));
    assert(g.values[0] is Str);
    assert forall|v: Text| v == a.of@ || v == b.of@ implies #[trigger] count_of(ctx, g.members, v)
        > 0 by {
        lemma_some_counted(ctx, g.members, v);
    }
    assert(count_of(ctx, g.members, a.of@) > 0 && count_of(ctx, g.members, b.of@) > 0);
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
            let k = choose|k: int| 0 <= k < g.members.len() && g.members[k] == m;
            assert(member_told(ctx, g.members[k], a, b, id, ip));
            lemma_counted_value(ctx, m, id, arg);
        }
    }
}

// ---- What the lowering and the run have of a group
/// The world answers what is asked of a group of such rows.
#[verifier::spinoff_prover]
proof fn lemma_joined_env(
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
    x: Text,
    y: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
        match_by(ctx.query).len() > 0,
        g.members.len() > 0,
        first_of(g).groups == Map::<Seq<Text>, nat>::empty(),
        variables(ctx.query).contains(x) && variables(ctx.query).contains(y),
        are_two(made.first, x, y),
    ensures
        env_fits(made.last, group_asked(ctx, g, Map::empty()), w),
{
    let (q, first) = (group_asked(ctx, g, Map::empty()), first_of(g));
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_tied_grown(of, made, ctx.query, steps, parts, lines, join);
    let (last, end) = (made.last, join.l);
    lemma_two_kept(made.first, last, x, y);
    assert(super::fits::widens(last, end));
    assert forall|i: int| 0 <= i < last.inputs@.len() implies super::fits::comes_from(
        (#[trigger] last.inputs@[i]).source,
        seen(q, last.inputs@[i].var@).from,
    ) by {
        let v = last.inputs@[i].var@;
        assert(v == x || v == y);
        lemma_event_of(ctx, variables(ctx.query), first.picks, v);
        assert(seen(q, v).from == super::meaning::stages::events::source_of(ctx, v));
    }
}

// ---- One group
/// The condition can be asked where there is an event of each variable and `$n` has a whole number.
#[verifier::spinoff_prover]
proof fn lemma_both(l: Lowering, q: Asked, part: Part, x: Text, y: Text, at: ByteSpan)
    requires
        part.is matches Kind::And(of) && of@.len() == 3 && is_variable(of@[0], x) && is_variable(
            of@[1],
            y,
        ) && is_over(of@[2], 3),
        stands_off(part, at),
        forall|other: ByteSpan| #[trigger] q.totals.contains_key(other) ==> other == at,
        l.outcomes.has("n"@),
        !l.outcomes.has(x) && !l.outcomes.has(y),
        !holds_enum(l, "n"@),
        are_two(l, x, y),
        x != "n"@ && y != "n"@,
        held(q, "n"@) is Int,
        !q.typed.dom().contains("n"@),
        exists_named(q, x) && exists_named(q, y),
    ensures
        test_ready(l, Ctx::Grouped, q, part, 0),
{
    let of = children(part);
    assert(of.len() == 3);
    let (one, two, three) = (of[0], of[1], of[2]);
    assert(is_smaller_than(one, part));
    assert(is_smaller_than(two, part));
    assert(is_smaller_than(three, part));
    assert(stands_off(one, at) && stands_off(two, at) && stands_off(three, at));
    assert(!counts_rows(l, children(three)[0])) by {
        assert(is_variable(children(three)[0], "n"@));
        if counted_input(l, "n"@) is Some {
            let i = counted_input(l, "n"@)->0;
            lemma_input_from(l.inputs@, "n"@, 0);
            lemma_input_from(l.inputs@, "%"@ + "n"@, 0);
            assert(l.inputs@[i].source is Events);
        }
    }
    lemma_there(l, q, one, x, at);
    lemma_there(l, q, two, y, at);
    lemma_over(l, q, three, at);
    assert forall|i: int| 0 <= i < of.len() && is_smaller_than(of[i], part) implies test_ready(
        l,
        Ctx::Grouped,
        q,
        #[trigger] of[i],
        1,
    ) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    assert(ready(l, Ctx::Grouped, q, part, 0));
}

/// The condition can be asked after the line of the count.
#[verifier::spinoff_prover]
proof fn lemma_condition(
    steps: Steps,
    ctx: Pages,
    g: Group,
    totals: Map<ByteSpan, Value>,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        is_apart(ctx.query),
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        is_lowered(steps, a.of@, b.of@),
        is_plain(ctx, g, a.of@, b.of@),
        totals_allowed(ctx, ctx.query.outcome@, 1, g, totals),
    ensures
        super::conditions::lines_ready(
            steps.at[1],
            Ctx::Grouped,
            asked_at(group_asked(ctx, g, totals), ctx.query.outcome@, 1),
            ctx.query.condition@,
        ),
{
    hide(test_ready);
    hide(totals_allowed);
    hide(countable);
    hide(count_of);
    let q = group_asked(ctx, g, totals);
    let end = asked_at(q, ctx.query.outcome@, 1);
    assert(assigned(ctx.query.outcome@[0]) is Some && name_in(ctx.query.outcome@[0]) == "n"@);
    lemma_held_first(ctx, g, totals);
    assert forall|v: Text| v == a.of@ || v == b.of@ implies #[trigger] exists_named(end, v) by {
        lemma_counts(ctx, g, countable(ctx.query), v);
        assert(end.counts == q.counts);
    }
    assert(exists_named(end, a.of@) && exists_named(end, b.of@));
    let l = steps.at[1];
    assert forall|name: Text|
        (#[trigger] input_of(l, name)) matches Some(i) && none_optional(l, i) implies exists_named(
        end,
        name,
    ) by {
        assert(name == a.of@ || name == b.of@);
    }
    let all = said(ctx.query.condition@[0]);
    assert(ctx.query.condition@[0].says == Says::Part(all));
    lemma_both(l, end, all, a.of@, b.of@, part_in(ctx.query.outcome@[0]).at);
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
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        is_apart(ctx.query),
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        in_turn(ctx.query.outcome@, 1),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[1], l),
        is_lowered(steps, a.of@, b.of@),
        is_plain(ctx, g, a.of@, b.of@),
        env_fits(l, group_asked(ctx, g, Map::empty()), w),
    ensures
        can_ask(steps, l, ctx, 1, w, at, g, row),
{
    hide(is_rule_of_two);
    hide(super::conditions::lines_ready);
    hide(comes_before);
    hide(has_asked);
    hide(env_fits);
    hide(is_plain);
    hide(is_lowered);
    hide(told_apart);
    hide(totals_allowed);
    hide(countable);
    hide(group_asked);
    hide(asked_at);
    let lines = ctx.query.outcome@;
    assert(lines.len() == 1) by {
        reveal(is_rule_of_two);
    }
    assert forall|totals: Map<ByteSpan, Value>| #[trigger]
        are_totals(l, ctx, 1, g, row, totals) implies {
        let q = group_asked(ctx, g, totals);
        &&& lines_asked(steps, lines, 1, Ctx::Grouped, q)
        &&& env_fits(l, asked_at(q, lines, 1), w)
        &&& super::conditions::lines_ready(
            steps.at[1],
            Ctx::Grouped,
            asked_at(q, lines, 1),
            ctx.query.condition@,
        )
        &&& told_apart(
            w,
            sets_of(steps.made[1].after),
            at,
            row,
            values_by(asked_at(q, lines, 1), told_from(lines, 1)),
        )
    } by {
        let q = group_asked(ctx, g, totals);
        assert(lines_asked(steps, lines, 1, Ctx::Grouped, q));
        assert(stand_apart(steps, lines, 1, q));
        lemma_env(l, ctx, w, g, totals);
        lemma_condition(steps, ctx, g, totals, a, b, login, id, ip);
        lemma_told_apart(steps, lines, true, 1, l, q, w, at, row);
    }
}

/// The premises about what is asked of the groups are met by the rule, wherever its groups are
/// plain.
#[verifier::spinoff_prover]
proof fn lemma_joined_met(
    steps: Steps,
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    windows: Seq<Option<Span>>,
    members: Seq<Member>,
    names: Seq<Text>,
    aims: Seq<Aim>,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        is_apart(ctx.query),
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        in_turn(ctx.query.outcome@, 1),
        steps_through(steps, ctx.query.outcome@, true, true),
        proved_in(steps.at[0]),
        comes_before(steps.at[1], l),
        is_lowered(steps, a.of@, b.of@),
        forall|span: Option<Span>, g: Group| #[trigger]
            pages(ctx, windows, members, span).contains(g) ==> is_plain(ctx, g, a.of@, b.of@)
                && env_fits(l, group_asked(ctx, g, Map::empty()), w),
    ensures
        groups_ask(steps, l, ctx, 1, w, at, windows, members, names, aims),
{
    hide(is_rule_of_two);
    hide(is_apart);
    hide(is_plain);
    hide(is_lowered);
    hide(is_steady);
    hide(can_ask);
    hide(shows_group);
    hide(env_fits);
    hide(steps_through);
    hide(comes_before);
    hide(proved_in);
    hide(countable);
    hide(in_turn);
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
        assert(match_by(ctx.query).len() == 1 && ctx.query.outcome@.len() >= 1 && assigned(
            ctx.query.outcome@[0],
        ) is Some && (part_in(ctx.query.outcome@[0]).is matches Kind::Call(call) && call.name@
            == "count"@)) by {
            reveal(is_rule_of_two);
        }
        assert(g.values.len() == 1 && g.values[0] is Str && (part_in(
            ctx.query.outcome@[0],
        ).is matches Kind::Call(call) && are_single(asked_values(ctx, g.members, call)))) by {
            reveal(is_plain);
        }
        lemma_steady_of(l, ctx, names, aggs, aims, g, t);
        lemma_can_ask(steps, l, ctx, w, at, g, t.row, a, b, login, id, ip);
    }
}

// ---- The premises of the groups
/// The argument of the count can be asked of each joined row.
#[verifier::spinoff_prover]
proof fn lemma_joined_arguments(
    f: Given,
    steps: Steps,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        names_told(a, b, ip),
        path_plain(id),
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@,
        are_two(steps.at[0], a.of@, b.of@),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> member_told(
                ctx,
                mem,
                a,
                b,
                id,
                ip,
            ),
    ensures
        arguments_ready(steps, ctx, 1, own_of(f, ctx, lines, join)),
{
    let own = own_of(f, ctx, lines, join);
    let (query, x) = (ctx.query, a.of@);
    let first = steps.at[0];
    assert forall|row: Record, span: Option<Span>, mem: Member, k: int|
        #![trigger is_of(ctx, own, row, span, mem), steps.at[k]]
        is_of(ctx, own, row, span, mem) && 0 <= k < 1 implies {
        let call = call_in(query.outcome@, k);
        &&& ready(steps.at[k], Ctx::Above, asked_of(ctx, mem), argument(call, 0)->0, 1)
        &&& super::grouped::is_read(ctx, mem, call)
    } by {
        let call = call_in(query.outcome@, 0);
        let arg = argument(call, 0)->0;
        lemma_row_there(ctx, span, mem, x, b.of@);
        assert(member_told(ctx, mem, a, b, id, ip));
        assert(variables(query).contains(x));
        assert(is_input(first, x));
        let i = input_of(first, x)->0;
        lemma_field_ready(first, ctx, mem, x, i, id, arg);
        lemma_arg_read(ctx, mem, call, x, id);
    }
}

/// What stands above the `group` can be asked of the groups of the rows that the run gives.
#[verifier::spinoff_prover]
proof fn lemma_joined_asked_groups(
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
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
    by: Seq<(String, crate::form::Term)>,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        made.by && made.grouped,
        joined_asked(ctx, asked, w, f.lie, join.l, made.window->0),
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        is_apart(ctx.query),
        names_told(a, b, ip),
        path_plain(id),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@,
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        in_turn(ctx.query.outcome@, 1),
        are_two(made.first, a.of@, b.of@),
        is_lowered(steps, a.of@, b.of@),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> member_told(
                ctx,
                mem,
                a,
                b,
                id,
                ip,
            ),
    ensures
        super::headed::groups_asked(
            steps,
            made.last,
            ctx,
            1,
            w,
            at,
            by,
            own_of(f, ctx, lines, join),
        ),
{
    hide(is_lowered);
    hide(are_two);
    hide(is_apart);
    hide(are_tied);
    hide(joined_asked);
    let own = own_of(f, ctx, lines, join);
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    assert(match_by(query).len() == 1);
    assert(plain_query(ctx) && may_lack(query) == Set::<Text>::empty() && groups_read(query).len()
        == 0 && !ctx.base.search) by {
        reveal(joined_asked);
    }
    assert(steps_through(steps, query.outcome@, true, true) && proved_in(steps.at[0])
        && comes_before(steps.at[1], made.last)) by {
        reveal(are_tied);
    }
    assert forall|windows: Seq<Option<Span>>, members: Seq<Member>, rows: Table| #[trigger]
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
            a,
            b,
            id,
            ip,
        ) && members[i].groups == Map::<Seq<Text>, nat>::empty() by {
            assert(own(windows[i])(rows[i], members[i]));
            assert(is_of(ctx, own, rows[i].row, windows[i], members[i]));
            lemma_row_there(ctx, windows[i], members[i], x, y);
        }
        assert forall|span: Option<Span>, g: Group| #[trigger]
            pages(ctx, windows, members, span).contains(g) implies is_plain(ctx, g, x, y)
            && env_fits(made.last, group_asked(ctx, g, Map::empty()), w) by {
            let some = members_at(windows, members, members.len(), span);
            lemma_at_from(windows, members, members.len(), span);
            lemma_grouped_from(ctx, span, some, members);
            let h = choose|h: int|
                0 <= h < grouped(ctx, span, some).len() && grouped(ctx, span, some)[h] == g;
            assert(is_from(ctx, g, members));
            lemma_joined_plain(ctx, g, members, a, b, login, id, ip);
            assert(first_of(g).groups == Map::<Seq<Text>, nat>::empty()) by {
                assert(members.contains(g.members[0]));
                let k = choose|k: int| 0 <= k < members.len() && members[k] == g.members[0];
                assert(members[k].groups == Map::<Seq<Text>, nat>::empty());
            }
            assert(variables(query).contains(x) && variables(query).contains(y));
            assert(are_tied(of, made, query, steps, parts, lines, join) && joined_asked(
                ctx,
                asked,
                w,
                f.lie,
                join.l,
                made.window->0,
            ) && are_two(made.first, x, y)) by {
                reveal(are_tied);
                reveal(joined_asked);
                reveal(are_two);
            }
            lemma_joined_env(of, made, steps, parts, lines, join, ctx, asked, w, f.lie, g, x, y);
        }
        lemma_joined_met(
            steps,
            made.last,
            ctx,
            w,
            at,
            windows,
            members,
            names_of(by),
            aims_of(query.outcome@, 1),
            a,
            b,
            login,
            id,
            ip,
        );
    }
}

/// The same as [`lemma_joined_grouped`], for a rule whose `condition` stands off the count.
#[verifier::spinoff_prover]
proof fn lemma_grouped_apart(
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
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        made.by && made.grouped,
        joined_asked(ctx, asked, w, f.lie, join.l, made.window->0),
        1 < join.links.len(),
        rows_read(f, ctx, w, at, made, lines, join),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> member_told(
                ctx,
                mem,
                a,
                b,
                id,
                ip,
            ),
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        names_told(a, b, ip),
        path_plain(id),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@,
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        ends_fit(ctx),
        is_apart(ctx.query),
    ensures
        is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join),
{
    hide(is_apart);
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    assert(x != y);
    assert(variables(query).contains(x) && variables(query).contains(y));
    assert(plain_lines(query) && lists_plain(query) && query.matched@.len() <= 1 && source_of(
        ctx,
        x,
    ) is Events && source_of(ctx, y) is Events);
    lemma_rule_denies(query, a, b, login, id, ip);
    lemma_two_inputs(of, made, steps, parts, lines, join, ctx, x, y);
    lemma_joined_lowered(of, made, steps, parts, lines, join, query, a, b, login, id, ip);
    assert(steps.at[0] == made.first);
    lemma_joined_arguments(f, steps, lines, join, ctx, a, b, login, id, ip);
    assert forall|by: Seq<(String, crate::form::Term)>|
        super::headed::groups_asked(
            steps,
            made.last,
            ctx,
            1,
            w,
            at,
            by,
            own_of(f, ctx, lines, join),
        ) by {
        lemma_joined_asked_groups(
            f,
            of,
            made,
            steps,
            parts,
            lines,
            join,
            ctx,
            asked,
            w,
            at,
            a,
            b,
            login,
            id,
            ip,
            by,
        );
    }
}

/// What is asked of the groups of such a rule is so of those that the run gives it.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_grouped(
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
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        made.by && made.grouped,
        joined_asked(ctx, asked, w, f.lie, join.l, made.window->0),
        1 < join.links.len(),
        rows_read(f, ctx, w, at, made, lines, join),
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> member_told(
                ctx,
                mem,
                a,
                b,
                id,
                ip,
            ),
        is_rule_of_two(ctx.query, a, b, login, id, ip),
        names_told(a, b, ip),
        path_plain(id),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == a.of@ || v == b.of@,
        countable(ctx.query).contains(a.of@),
        countable(ctx.query).contains(b.of@),
        ends_fit(ctx),
    ensures
        is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join),
{
    if is_apart(ctx.query) {
        lemma_grouped_apart(
            f,
            of,
            made,
            steps,
            parts,
            lines,
            join,
            ctx,
            asked,
            w,
            at,
            a,
            b,
            login,
            id,
            ip,
        );
    } else {
        // No premise says so: where a part of `condition` stands where the count does, the lines
        // cannot be asked.
        assume(false);
    }
}

} // verus!
