//! The theorem of a whole text holds of the rule of two joined events, with no premise about what the
//! code does to it.
//!
//! The rule is that of `yaral::rule_asked`, of plain fields (`joined_met::is_joined_rule`):
//!
//! ```text
//! events:    $e1.principal.hostname = $ip
//!            $e2.principal.hostname = $ip
//!            $e1.metadata.product_name = "opentide"
//! match:     $ip over 5m
//! outcome:   $n = count($e1.metadata.product_log_id)
//! condition: $e1 and $e2 and $n > 3
//! ```
//!
//! `yaral::lone_answers` is the same of a rule of one event. What [`lemma_joined_answers`] asks is of
//! the profile (`lone_answers::has_count`), and of the query, the schema and the run
//! ([`is_joined_run`]). Of the open questions it takes one as answered: two variables may be one event
//! (`same_event`). Of the other answer, which the plan asks for too, nothing is proved. What the
//! rows have under the two names of the rule is said outright ([`each_counts_so`]), by no lowering.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Key, Text, Value, key, keys, two_to};
use opentide_yaral::reading::{File, Kind, Part, Path, Query, Says, Sign, Window as Matched};
use vstd::prelude::*;

use super::Ctx;
use super::Lowering;
use super::aboved::lemma_row_picks;
use super::allowed::{
    are_met, first_is_free, found_gives, is_group_of, lemma_are_of, lemma_kept_places, met_by,
    plain_rule, rows_allowed,
};
use super::answers::{answers_file, begins_rule, lemma_rule_answers, rule_is_fed};
use super::entire::are_groups_of;
use super::fits::{fits, result_column};
use super::found_groups::{found_by, lemma_of_match, rows_ended};
use super::free::{groups_by_text, lemma_first_free};
use super::joined_grouped::member_told;
use super::joined_met::{
    gives_one, gives_text, is_joined_rule, joined_gives, lemma_joined_met, lemma_joined_rule,
    lemma_joined_told,
};
use super::left_so::reads_events;
use super::lines::are_lines;
use super::lone_answers::{
    has_count, has_time, host_is_text, lemma_from_events, lemma_has_span, lemma_reads_so,
    lemma_reads_so_of, lemma_run_so,
};
use super::lone_example::lemma_two_to_positive;
use super::lone_fed::{events_read, run_read};
use super::lone_grouped::{is_from, lemma_grouped_from};
use super::meaning::asked::Asked;
use super::meaning::stages::after::{Found, first_of, found_of, group_asked, match_held, shown};
use super::meaning::stages::conditions::condition_met;
use super::meaning::stages::events::{Ctx as Pages, Member, Picks, joined, source_of};
use super::meaning::stages::groups::{Group, Span, grouped, keeps, spans, spans_of, window_of};
use super::meaning::stages::outcomes::{
    assign_all, assignment, calls_of, is_called_at, is_total, totals_fit,
};
use super::meaning::stages::reads::{match_by, variables};
use super::meaning::{
    atom, eaches, eaches_of, holds as test_holds, ordered, tested, value, value_in,
};
use super::members::lemma_variables_once;
use super::page::rows_fit;
use super::parts::children;
use super::query::assembled;
use super::returned::{is_ordinary_rule, source_feeds, takes_none};
use super::rule_asked::{lemma_rule_covered, lemma_rule_denies, said};
use super::rule_met::{is_over, stands_off};
use super::shown::part_in;
use super::spans::Lie;
use super::started::{is_new, names_field, names_read};
use super::stood::{defines, plain_query, type_by};
use super::zeroed::{path_of, values_plain, values_typed, zeros_plain, zeros_typed};
use crate::told::rows::within;
use crate::told::{gives, second};

verus! {

/// What the theorem asks of the query, of the schema and of the run ([`lemma_joined_answers`]).
pub(super) open spec fn is_joined_run(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> bool {
    &&& is_joined_rule(ctx.query, a, b, login, id, ip)
    &&& window_of(ctx.query) == Some(asked)
    &&& host_is_text(a) && host_is_text(b)
    &&& joined_gives(ctx, asked, w, lie, a, b, id)
    &&& has_time(ctx)
    &&& zeros_typed(
        ctx,
    )
    // Two variables may be one event: no page says it, and the theorem is of this answer alone.
    &&& !second(ctx.base.env, "yaral:same_event"@)
}

// ---- The groups
/// A joined row of a window of such a rule has one address and one value of the field that is
/// counted, as its run says.
#[verifier::spinoff_prover]
proof fn lemma_window_told(
    ctx: Pages,
    span: Option<Span>,
    m: Member,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        plain_query(ctx),
        events_read(ctx, a.of@),
        events_read(ctx, b.of@),
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
        joined(ctx, keeps(ctx, span)).contains(m),
    ensures
        member_told(ctx, m, a, b, id, ip),
{
    hide(plain_query);
    hide(joined);
    hide(gives_text);
    hide(gives_one);
    hide(member_told);
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    lemma_joined_rule(query, a, b, login, id, ip);
    lemma_variables_once(ctx);
    let vars = variables(query);
    assert(vars.contains(x) && vars.contains(y));
    lemma_row_picks(ctx, vars, span, m);
    assert forall|v: Text| #[trigger] variables(query).contains(v) implies m.picks.contains_key(v)
        && events_read(ctx, v) by {
        let i = choose|i: int| 0 <= i < vars.len() && vars[i] == v;
        assert(m.picks.contains_key(vars[i]));
        assert(v == x || v == y);
    }
    super::lone_fed::lemma_all_read(ctx, m.picks);
    lemma_joined_told(ctx, span, m, a, b, login, id, ip);
}

/// Each group of the rule is of one address.
#[verifier::spinoff_prover]
proof fn lemma_by_text(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        !ctx.base.search,
        plain_query(ctx),
        events_read(ctx, a.of@),
        events_read(ctx, b.of@),
        gives_text(ctx, a),
        gives_text(ctx, b),
        gives_one(ctx, id),
    ensures
        groups_by_text(ctx),
{
    hide(plain_query);
    hide(gives_text);
    hide(gives_one);
    hide(member_told);
    hide(joined);
    hide(grouped);
    let query = ctx.query;
    lemma_joined_rule(query, a, b, login, id, ip);
    assert forall|g: Group| #[trigger] is_group_of(ctx, g) implies super::shown::is_of_match(ctx, g)
        && g.values.len() == 1 && g.values[0] is Str && !super::meaning::stages::after::first_of(
        g,
    ).held.typed.dom().contains("n"@) by {
        let (of, span) = choose|of: spec_fn(Option<Span>) -> Seq<Member>, span: Option<Span>|
            #![trigger super::entire::orders(ctx, of), spans(ctx).contains(span)]
            super::entire::orders(ctx, of) && spans(ctx).contains(span) && grouped(
                ctx,
                span,
                of(span),
            ).contains(g);
        let members = of(span);
        lemma_of_match(ctx, span, members);
        lemma_grouped_from(ctx, span, members, members);
        let h = choose|h: int|
            0 <= h < grouped(ctx, span, members).len() && grouped(ctx, span, members)[h] == g;
        assert(is_from(ctx, g, members));
        let m = g.members[0];
        assert(members.contains(m));
        assert(joined(ctx, keeps(ctx, span)).contains(m)) by {
            assert(members.to_multiset() == joined(ctx, keeps(ctx, span)).to_multiset());
            members.to_multiset_ensures();
            joined(ctx, keeps(ctx, span)).to_multiset_ensures();
            assert(members.to_multiset().count(m) > 0);
        }
        lemma_window_told(ctx, span, m, a, b, login, id, ip);
        assert(member_told(ctx, m, a, b, id, ip) ==> m.held.values.contains_key(ip)
            && m.held.values[ip] is Str && !m.held.typed.dom().contains("n"@)) by {
            reveal(member_told);
        }
        assert(super::meaning::stages::groups::match_value(ctx, m, match_by(query)[0]) == Some(
            m.held.values[ip],
        ));
    }
}

// ---- The query by its pages
/// What `match` lists is the field of a text that each of the two variables has, of two lines.
#[verifier::spinoff_prover]
proof fn lemma_two_zeros(ctx: Pages, a: Path, b: Path, login: Path, id: Path, ip: Text)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        !ctx.base.search,
        host_is_text(a),
        host_is_text(b),
        source_of(ctx, a.of@) is Events,
        source_of(ctx, b.of@) is Events,
    ensures
        zeros_plain(ctx),
        values_plain(ctx),
{
    let query = ctx.query;
    lemma_joined_rule(query, a, b, login, id, ip);
    assert(path_of(query, 0) == a && path_of(query, 1) == b) by {
        assert(defines(query, 0, ip) && defines(query, 1, ip));
    }
    assert forall|p: Picks| (#[trigger] type_by(ctx, p, 0)) is Text by {
        lemma_from_events(ctx, variables(query), p, a.of@);
    }
    assert forall|p: Picks| (#[trigger] type_by(ctx, p, 1)) is Text by {
        lemma_from_events(ctx, variables(query), p, b.of@);
    }
    assert forall|y: Text, i: int| #[trigger] defines(query, i, y) implies !names_field(
        query,
        y,
    ) by {}
}

/// The rule is an ordinary one by the pages it is read by.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_ordinary(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_run(ctx, asked, w, lie, a, b, login, id, ip),
    ensures
        is_ordinary_rule(ctx, asked),
        groups_by_text(ctx),
        plain_rule(ctx),
{
    hide(gives_text);
    hide(gives_one);
    hide(events_read);
    hide(zeros_plain);
    hide(values_plain);
    hide(plain_query);
    hide(first_is_free);
    hide(groups_by_text);
    hide(spans_of);
    hide(run_read);
    let query = ctx.query;
    let (x, y) = (a.of@, b.of@);
    lemma_joined_rule(query, a, b, login, id, ip);
    lemma_run_so(ctx, w);
    assert(variables(query).contains(x) && variables(query).contains(y));
    assert(source_of(ctx, x) is Events && source_of(ctx, y) is Events);
    assert(plain_query(ctx)) by {
        reveal(plain_query);
        assert(ctx.data.stages.dom() =~= Set::<Text>::empty());
    }
    lemma_two_zeros(ctx, a, b, login, id, ip);
    lemma_has_span(ctx, asked, lie, x);
    lemma_by_text(ctx, a, b, login, id, ip);
    lemma_first_free(ctx, a, b, login, id, ip);
    assert(reads_events(ctx)) by {
        assert(source_of(ctx, x) is Events);
    }
    assert(plain_rule(ctx));
    assert(super::ruled::query_asked(ctx, asked));
}

/// What a row has under the names of the rule, where `v` is the value of its `count`: the address of
/// the group, and the count.
pub(super) open spec fn counts_so(
    ctx: Pages,
    w: World,
    here: Scope,
    ip: Text,
    g: Group,
    v: Value,
) -> bool {
    &&& is_group_of(ctx, g)
    &&& is_total(ctx, g.members, calls_of(ctx.query)[0].1, v)
    &&& v matches Value::Int(n) && n > 3
    &&& gives(w, means::Term::Field(ip, None), here, g.values[0])
    &&& gives(w, means::Term::Field("n"@, None), here, v)
}

/// Whether each row of a table has that ([`counts_so`]), of some group and a value of its `count`.
pub(super) open spec fn each_counts_so(
    ctx: Pages,
    w: World,
    at: Scope,
    ip: Text,
    out: Table,
) -> bool {
    forall|i: int|
        0 <= i < out.len() ==> exists|g: Group, v: Value| #[trigger]
            counts_so(ctx, w, Scope { row: (#[trigger] out[i]).row, ..at }, ip, g, v)
}

// ---- What it says of a row
/// What the placeholder and the count of the rule hold in a group.
#[verifier::spinoff_prover]
proof fn lemma_holds_so(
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
        is_joined_rule(ctx.query, a, b, login, id, ip),
        g.values.len() == 1,
        totals.contains_key(part_in(ctx.query.outcome@[0]).at),
    ensures
        ({
            let v = totals[part_in(ctx.query.outcome@[0]).at];
            let held = found_of(ctx, g, totals).asked.held;
            &&& held.contains_key(ip) && held[ip] == g.values[0]
            &&& held.contains_key("n"@) && held["n"@] == v
        }),
{
    let query = ctx.query;
    let lines = query.outcome@;
    let q = group_asked(ctx, g, totals);
    let count = part_in(lines[0]);
    let v = totals[count.at];
    assert(ip != "n"@);
    reveal_with_fuel(match_held, 2);
    assert(q.held[ip] == g.values[0] && q.held.contains_key(ip));
    assert(lines.drop_last() =~= Seq::empty());
    assert(assignment(lines.last()) == Some(("n"@, count)));
    assert(value(q, count, 0) == v);
    assert(Asked { held: q.held, ..q } == q);
    assert(assign_all(q, lines.drop_last()) == q.held);
    assert(assign_all(q, lines) == q.held.insert("n"@, v));
}

/// `$n > 3` holds only where `$n` is over 3.
#[verifier::spinoff_prover]
proof fn lemma_only_over(q: Asked, part: Part, at: ByteSpan, n: int)
    requires
        is_over(part, 3),
        stands_off(part, at),
        forall|x: ByteSpan| #[trigger] q.totals.contains_key(x) ==> x == at,
        !q.search,
        q.held.contains_key("n"@),
        q.held["n"@] == Value::Int(n),
        !q.typed.dom().contains("n"@),
        test_holds(q, part, 1),
    ensures
        n > 3,
{
    if let Kind::Compare(left, _, right, _) = part.is {
        assert(children(part) =~= seq![*left, *right]);
        assert(children(part)[0] == *left && children(part)[1] == *right);
        assert(stands_off(*left, at));
        assert(stands_off(*right, at));
        assert(!q.totals.dom().contains(left.at));
        assert(!q.totals.dom().contains(right.at));
        assert(eaches(*left) =~= Seq::empty() && eaches(*right) =~= Seq::empty());
        assert(eaches_of(part) =~= Seq::empty());
        assert(value_in(q, *left, 2, None) == Value::Int(n));
        assert(value_in(q, *right, 2, None) == Value::Int(3));
        assert(tested(q, part, 1));
        assert(atom(q, part, 1, None));
        assert(ordered(Value::Int(n), Value::Int(3), Sign::Gt));
        let unit = two_to(1074) as int;
        lemma_two_to_positive(1074);
        assert(key(Value::Int(n)) == Key::Number(n * unit));
        assert(key(Value::Int(3)) == Key::Number(3 * unit));
        if n <= 3 {
            assert(n * unit <= 3 * unit) by (nonlinear_arith)
                requires
                    n <= 3,
                    unit > 0,
            ;
            assert(!(keys(Key::Number(n * unit), Key::Number(3 * unit)) is After));
        }
    }
}

/// A group of the rule whose condition is met counts over 3.
#[verifier::spinoff_prover]
proof fn lemma_met_over(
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
        is_joined_rule(ctx.query, a, b, login, id, ip),
        !ctx.base.search,
        g.values.len() == 1,
        !first_of(g).held.typed.dom().contains("n"@),
        totals_fit(ctx, g.members, totals),
        condition_met(found_of(ctx, g, totals).asked, ctx.query.condition@),
    ensures
        ({
            let v = totals[calls_of(ctx.query)[0].0];
            &&& is_total(ctx, g.members, calls_of(ctx.query)[0].1, v)
            &&& v matches Value::Int(n) && n > 3
            &&& found_of(ctx, g, totals).asked.held.contains_key(ip)
            &&& found_of(ctx, g, totals).asked.held[ip] == g.values[0]
            &&& found_of(ctx, g, totals).asked.held.contains_key("n"@)
            &&& found_of(ctx, g, totals).asked.held["n"@] == v
        }),
{
    hide(is_total);
    let query = ctx.query;
    let count = part_in(query.outcome@[0]);
    lemma_rule_denies(query, a, b, login, id, ip);
    let call = calls_of(query)[0].1;
    assert(calls_of(query)[0].0 == count.at);
    assert(totals.contains_key(calls_of(query)[0].0) && is_total(
        ctx,
        g.members,
        call,
        totals[count.at],
    ));
    assert(call.name@ == "count"@);
    let v = totals[count.at];
    let n = match v {
        Value::Int(n) => n,
        _ => 0,
    };
    assert(v == Value::Int(n)) by {
        reveal(is_total);
        reveal_strlit("count");
        reveal_strlit("window.first");
        reveal_strlit("window.last");
        assert("count"@.len() == 5 && "window.first"@.len() == 12 && "window.last"@.len() == 11);
    }
    lemma_holds_so(ctx, g, totals, a, b, login, id, ip);
    let asked = found_of(ctx, g, totals).asked;
    assert forall|x: ByteSpan| #[trigger] asked.totals.contains_key(x) implies x == count.at by {
        assert(is_called_at(query, x));
    }
    let all = said(query.condition@[0]);
    assert(query.condition@[0].says == Says::Part(all));
    assert(test_holds(asked, all, 0));
    if let Kind::And(of) = all.is {
        let more = of@[2];
        assert(children(all) =~= of@);
        assert(children(all)[2] == more);
        assert(stands_off(more, count.at));
        assert(test_holds(asked, of@[2], 1));
        lemma_only_over(asked, more, count.at, n);
    }
}

/// The names of the rule are read as columns.
proof fn lemma_names_so(
    l: Lowering,
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(query, a, b, login, id, ip),
        names_read(l, query),
    ensures
        result_column(l, ip, Ctx::Grouped),
        result_column(l, "n"@, Ctx::Grouped),
{
    assert(super::started::gives_name(query.outcome@[0], "n"@));
    assert(super::started::is_named_by(match_by(query)[0], ip));
}

/// The rows that the meaning allows, read by a lowering that reads each variable by its name, have
/// that.
#[verifier::spinoff_prover]
proof fn lemma_rows_say(
    l: Lowering,
    ctx: Pages,
    w: World,
    at: Scope,
    out: Table,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        is_joined_rule(ctx.query, a, b, login, id, ip),
        !ctx.base.search,
        plain_rule(ctx),
        groups_by_text(ctx),
        names_read(l, ctx.query),
        rows_allowed(l, ctx, w, at, out),
    ensures
        each_counts_so(ctx, w, at, ip, out),
{
    hide(is_joined_rule);
    hide(plain_rule);
    hide(is_total);
    hide(found_of);
    hide(are_groups_of);
    hide(found_gives);
    hide(rows_ended);
    hide(condition_met);
    let query = ctx.query;
    let (groups, totals) = choose|groups: Seq<Group>, totals: Seq<Map<ByteSpan, Value>>|
        {
            &&& #[trigger] are_met(ctx, groups, totals)
            &&& rows_fit(l, Ctx::Grouped, w, at, out, met_by(ctx, groups, totals))
            &&& found_gives(ctx, met_by(ctx, groups, totals).map_values(|f: Found| shown(ctx, f)))
            &&& rows_ended(ctx, out, met_by(ctx, groups, totals), groups, totals)
        };
    let all = found_by(ctx, groups, totals);
    let met = |f: Found| condition_met(f.asked, query.condition@);
    let places = lemma_kept_places(all, met);
    lemma_are_of(ctx, groups);
    lemma_names_so(l, query, a, b, login, id, ip);
    assert forall|i: int| 0 <= i < out.len() implies exists|g: Group, v: Value| #[trigger]
        counts_so(ctx, w, Scope { row: (#[trigger] out[i]).row, ..at }, ip, g, v) by {
        let here = Scope { row: out[i].row, ..at };
        let n = places[i];
        let (g, t) = (groups[n], totals[n]);
        let f = found_of(ctx, g, t);
        assert(met_by(ctx, groups, totals)[i] == f);
        assert(is_group_of(ctx, g));
        assert(totals_fit(ctx, groups[n].members, totals[n]));
        assert(met(all[n]));
        lemma_met_over(ctx, g, t, a, b, login, id, ip);
        assert(fits(l, Ctx::Grouped, f.asked, w, here)) by {
            assert(within(here, at));
        }
        lemma_reads_so_of(l, f.asked, w, here);
        let v = t[calls_of(query)[0].0];
        assert(counts_so(ctx, w, here, ip, g, v));
    }
}

/// The module of a text that is read as the rule gives a run's events the rows that the meaning
/// allows, where its plan gives a table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_answers<'a, 's>(
    m: means::Module,
    source: Text,
    file: File,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    lie: Lie,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
)
    requires
        answers_file(m, source, file, Seq::<ByteSpan>::empty()),
        file.search is None,
        file.rules@.len() == 1,
        ctx.query == file.rules@[0],
        ctx.base.query == source,
        !(m.plans["main"@] is Opaque),
        has_count(),
        is_joined_run(ctx, asked, w, lie, a, b, login, id, ip),
    ensures
        table(w, m.plans["main"@], at) matches Ok(out) ==> exists|l: Lowering<'a, 's>|
            names_read(l, ctx.query) && #[trigger] rows_allowed(l, ctx, w, at, out),
        table(w, m.plans["main"@], at) matches Ok(out) ==> each_counts_so(ctx, w, at, ip, out),
{
    hide(is_ordinary_rule);
    hide(gives_text);
    hide(gives_one);
    let query = ctx.query;
    lemma_joined_ordinary(ctx, asked, w, lie, a, b, login, id, ip);
    lemma_joined_rule(query, a, b, login, id, ip);
    assert(rule_is_fed(m, source, ctx, asked, w, at)) by {
        assert forall|before: Lowering<'a, 's>, end: Lowering<'a, 's>, j: formal::Json|
            begins_rule(before, source) && crate::made::says_plan(j, m.plans["main"@])
                && end.session.large().len() == 0 && #[trigger] assembled(
                before,
                end,
                j,
                query,
            ) implies {
            &&& are_lines(before, query.outcome@, true)
            &&& takes_none(j, query)
            &&& source_feeds(before, end, j, ctx, asked, w, at)
        } by {
            lemma_rule_covered(before, query, a, b, login, id, ip);
            assert(is_new(before));
            lemma_reads_so(before, end, j, ctx, asked);
            lemma_joined_met(before, end, j, ctx, asked, w, at, lie, a, b, login, id, ip);
        }
    }
    assert(w.env == ctx.base.env && !ctx.base.search && values_typed(ctx)) by {
        reveal(joined_gives);
    }
    lemma_rule_answers(m, source, file, Seq::<ByteSpan>::empty(), ctx, asked, w, at);
    if let Ok(out) = table(w, m.plans["main"@], at) {
        let l = choose|l: Lowering<'a, 's>|
            names_read(l, query) && #[trigger] rows_allowed(l, ctx, w, at, out);
        lemma_rows_say(l, ctx, w, at, out, a, b, login, id, ip);
    }
}

} // verus!
