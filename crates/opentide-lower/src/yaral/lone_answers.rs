//! The theorem of a whole text holds of the rule of `yaral::lone_rule`, with no premise about what the
//! code does to it.
//!
//! `answers::lemma_rule_answers` is the theorem of any text with one rule, and asks of the lowering and
//! its plan what `answers::rule_is_fed` says. Here ([`lemma_lone_answers`]) it is the theorem of the
//! texts that are read as that rule. What it asks is of the profile ([`has_count`]), and of the query,
//! the schema and the run ([`is_lone_run`]): that the schema says that the address is a text
//! ([`host_is_text`]), what the run gives (`lone_met::run_gives`, [`has_time`],
//! `zeroed::zeros_typed`), and the pages' answer that two variables may be one event, which means
//! nothing for a rule of one. Of the module it asks that it is the one that `lower` gives the text
//! (`answers::answers_file`), where nothing of the text was too large, and that its `main` is no box.
//! What the rows have under the four names of the rule is said outright too ([`each_says_so`]), by no
//! lowering. That a rule and a run meet all of [`is_lone_run`] at once is proved in `yaral::lone_example`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::{Scope, Table};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{File, Kind, Operator, Part, Path, Query, Window as Matched};
use vstd::prelude::*;

use super::allowed::{
    are_met, first_is_free, found_gives, is_group_of, lemma_are_of, lemma_kept_places, met_by,
    rows_allowed,
};
use super::answers::{answers_file, begins_rule, lemma_rule_answers, rule_is_fed, the_profile};
use super::entire::are_groups_of;
use super::fits::rows_hold;
use super::fits::{fits, result_column};
use super::found_groups::{found_by, lemma_of_match, rows_ended};
use super::free::groups_by_text;
use super::lines::are_lines;
use super::lone_fed::{events_read, reads_text, rule_of_one};
use super::lone_free::{lemma_lone_free, lemma_sum_value};
use super::lone_grouped::{is_from, lemma_grouped_from, member_told, rows_told};
use super::lone_met::{lemma_event_told, lemma_lone_met, run_gives};
use super::lone_rule::{
    counts_once, is_field, is_lone_rule, lemma_lone_rule, lemma_rule_condition, lemma_rule_covered,
    lemma_rule_options,
};
use super::meaning::asked::{Asked, Root, Typing};
use super::meaning::fields::{start, steps_of, typed_after};
use super::meaning::stages::after::{Found, found_of, group_asked, match_held, shown};
use super::meaning::stages::conditions::{condition_met, may_lack};
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Ctx as Pages, Member, Picks, events_of, joined, rows_of, source_of,
};
use super::meaning::stages::groups::{Group, Span, grouped, keeps, spans, spans_of, window_of};
use super::meaning::stages::outcomes::{
    assign_all, assignment, calls_of, is_called_at, is_total, totals_fit,
};
use super::meaning::stages::reads::{match_by, variables};
use super::meaning::{applied, held, value};
use super::ordinary::only;
use super::page::rows_fit;
use super::parts::children;
use super::query::assembled;
use super::returned::{is_ordinary_rule, source_feeds, takes_none};
use super::rule_met::{is_sum, stands_off};
use super::shown::{is_variable, part_in};
use super::sourced::sources_plain;
use super::spans::{Lie, lemma_event_time, lemma_own_spans, lies, own_starts, span_at};
use super::started::{in_match, is_new, names_field, names_read};
use super::stood::{defined, defines, line_at, plain_lines, plain_query, type_by};
use super::whole::Made;
use super::zeroed::{path_of, values_plain, values_typed, zeros_plain, zeros_typed};
use super::{Ctx, Lowering};
use crate::told::rows::within;
use crate::told::{gives, second};

verus! {

// ---- What is asked of the profile, the schema and the run
/// What the profile of the module has, which a test of it reads: the meaning of each function that
/// is an expression or a test, the language's name, and a row for `count`.
pub(super) open spec fn has_count() -> bool {
    the_profile() matches Some(p) ==> {
        &&& rows_hold(p)
        &&& p.says().language == "yaral"@
        &&& p.says().rows.contains_key(("function"@, "count"@))
    }
}

/// Whether the schema says that the field of the address is a text.
pub(super) open spec fn host_is_text(host: Path) -> bool {
    typed_after(start(Root::Udm), steps_of(host)) is Text
}

/// Whether some event of the run has a time.
pub(super) open spec fn has_time(ctx: Pages) -> bool {
    exists|k: int| 0 <= k < ctx.data.events.len() && (#[trigger] ctx.data.events[k]).time is Some
}

/// What the theorem asks of the query, of the schema and of the run ([`lemma_lone_answers`]):
/// `yaral::lone_example` has a query and a run that meet all of it at once.
pub(super) open spec fn is_lone_run(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    host: Path,
    kind: Path,
    id: Path,
) -> bool {
    &&& is_lone_rule(ctx.query, host, kind, id)
    &&& window_of(ctx.query) == Some(asked)
    &&& host_is_text(host)
    &&& run_gives(ctx, asked, w, lie, id)
    &&& has_time(ctx)
    &&& zeros_typed(
        ctx,
    )
    // Two variables may be one event. The rule has one variable, so either answer means the same;
    // the theorems of every rule ask it.
    &&& !second(ctx.base.env, "yaral:same_event"@)
}

// ---- The groups
/// Each group of the rule is of one address.
#[verifier::spinoff_prover]
proof fn lemma_by_text(ctx: Pages, id: Path)
    requires
        !ctx.base.search,
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        rule_of_one(ctx.query, "e"@),
        match_by(ctx.query).len() == 1,
        is_variable(match_by(ctx.query)[0], "ip"@),
        events_read(ctx, "e"@),
        rows_told(ctx, id),
    ensures
        groups_by_text(ctx),
{
    hide(plain_query);
    hide(may_lack);
    hide(groups_read);
    hide(rule_of_one);
    hide(rows_told);
    hide(member_told);
    hide(joined);
    hide(grouped);
    let query = ctx.query;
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
        lemma_told(ctx, span, m, id);
        assert(member_told(ctx, m, id) ==> m.held.values.contains_key("ip"@)
            && m.held.values["ip"@] is Str && !m.held.typed.dom().contains("n"@)) by {
            reveal(member_told);
        }
        assert(super::meaning::stages::groups::match_value(ctx, m, match_by(query)[0]) == Some(
            m.held.values["ip"@],
        ));
    }
}

/// An event of a window is as the run says.
#[verifier::spinoff_prover]
proof fn lemma_told(ctx: Pages, span: Option<Span>, m: Member, id: Path)
    requires
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        rule_of_one(ctx.query, "e"@),
        events_read(ctx, "e"@),
        rows_told(ctx, id),
        joined(ctx, keeps(ctx, span)).contains(m),
    ensures
        member_told(ctx, m, id),
{
    hide(plain_query);
    hide(may_lack);
    hide(groups_read);
    hide(joined);
    let vars = seq!["e"@];
    lemma_picks_given(ctx, vars, span, m);
    lemma_event_told(ctx, vars, span, m, id);
}

/// The event behind a joined row has a value for the placeholder.
#[verifier::spinoff_prover]
proof fn lemma_picks_given(ctx: Pages, vars: Seq<Text>, span: Option<Span>, m: Member)
    requires
        plain_query(ctx),
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        rule_of_one(ctx.query, "e"@),
        events_read(ctx, "e"@),
        joined(ctx, keeps(ctx, span)).contains(m),
        vars =~= seq!["e"@],
    ensures
        super::stood::all_given(ctx, m.picks),
{
    hide(plain_query);
    hide(joined);
    let v = "e"@;
    assert(variables(ctx.query).contains(v));
    super::lone_fed::lemma_vars_one(ctx.query, vars, v);
    super::aboved::lemma_row_picks(ctx, vars, span, m);
    assert(vars[0] == v);
    let of = super::members::options_of(ctx, keeps(ctx, span));
    let every = super::chosen::all_picks(vars, of);
    let k = choose|k: int| 0 <= k < every.len() && every[k] == m.picks;
    super::chosen::lemma_picks_named(vars, of, k);
    let b = m.picks[v];
    assert(m.picks =~= only(v, b)) by {
        assert forall|u: Text| #[trigger] m.picks.dom().contains(u) implies u == v by {
            assert(vars.to_set().contains(u));
            assert(vars.contains(u));
        }
    }
    assert(super::ordinary::is_choice(ctx, only(v, b)));
}

// ---- The windows
/// An event with a time has a window.
proof fn lemma_has_span(ctx: Pages, asked: Matched, lie: Lie)
    requires
        variables(ctx.query).contains("e"@),
        source_of(ctx, "e"@) is Events,
        lies(ctx.base.env, asked, lie),
        asked.kind is Hop,
        has_time(ctx),
    ensures
        spans_of(ctx, asked).len() > 0,
{
    let k = choose|k: int|
        0 <= k < ctx.data.events.len() && (#[trigger] ctx.data.events[k]).time is Some;
    let t = ctx.data.events[k].time->0;
    lemma_event_time(ctx, "e"@, k, t);
    assert(lie.hop);
    vstd::arithmetic::div_mod::lemma_div_is_ordered(
        t - lie.size - lie.origin,
        t - lie.origin - lie.step,
        lie.step,
    );
    assert((t - lie.origin - lie.step) / lie.step == (t - lie.origin) / lie.step - 1) by {
        vstd::arithmetic::div_mod::lemma_div_plus_one(t - lie.origin - lie.step, lie.step);
    }
    let first = own_starts(lie, t)[0];
    assert(own_starts(lie, t).contains(first));
    let s = span_at(lie, first);
    lemma_own_spans(ctx, asked, lie, t, s);
    assert(spans_of(ctx, asked).contains(s));
}

// ---- The query by its pages
/// What `match` lists is one field of a text, of one line.
#[verifier::spinoff_prover]
proof fn lemma_one_zero(ctx: Pages, host: Path)
    requires
        !ctx.base.search,
        ctx.query.options@.len() == 0,
        match_by(ctx.query).len() == 1,
        is_variable(match_by(ctx.query)[0], "ip"@),
        forall|i: int, x: Text| #[trigger] defines(ctx.query, i, x) <==> i == 0 && x == "ip"@,
        defined(line_at(ctx.query, 0)) == Some(("ip"@, host)),
        is_field(host),
        host_is_text(host),
        source_of(ctx, "e"@) is Events,
    ensures
        zeros_plain(ctx),
        values_plain(ctx),
{
    let query = ctx.query;
    assert(path_of(query, 0) == host);
    assert forall|p: Picks| (#[trigger] type_by(ctx, p, 0)) is Text by {
        lemma_from_events(ctx, variables(query), p);
    }
    assert forall|y: Text, a: int| #[trigger] defines(query, a, y) implies !names_field(
        query,
        y,
    ) by {}
}

/// The variable of the rule reads events, whichever is chosen.
proof fn lemma_from_events(ctx: Pages, vars: Seq<Text>, p: Picks)
    requires
        source_of(ctx, "e"@) is Events,
    ensures
        events_of(ctx, vars, p).contains_key("e"@) ==> events_of(ctx, vars, p)["e"@].from is Events,
    decreases vars.len(),
{
    if vars.len() > 0 {
        lemma_from_events(ctx, vars.drop_last(), p);
    }
}

/// The rule is an ordinary one by the pages it is read by.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_ordinary(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_lone_run(ctx, asked, w, lie, host, kind, id),
    ensures
        is_ordinary_rule(ctx, asked),
        groups_by_text(ctx),
        super::allowed::plain_rule(ctx),
{
    hide(rule_of_one);
    hide(events_read);
    hide(rows_told);
    hide(zeros_plain);
    hide(values_plain);
    hide(plain_query);
    hide(first_is_free);
    hide(groups_by_text);
    hide(spans_of);
    hide(super::lone_fed::run_read);
    let query = ctx.query;
    lemma_lone_rule(query, host, kind, id);
    lemma_rule_options(query, host, kind, id);
    lemma_rule_condition(query, host, kind, id);
    lemma_run_so(ctx, w);
    assert(variables(query).contains("e"@));
    assert(plain_query(ctx)) by {
        lemma_lone_plain(ctx);
    }
    lemma_one_zero(ctx, host);
    lemma_has_span(ctx, asked, lie);
    lemma_by_text(ctx, id);
    lemma_lone_free(ctx);
    assert(super::left_so::reads_events(ctx)) by {
        assert(source_of(ctx, "e"@) is Events);
    }
    assert(super::allowed::plain_rule(ctx));
    assert(super::ruled::query_asked(ctx, asked));
}

/// What a run that is read so gives the pages to ask with.
proof fn lemma_run_so(ctx: Pages, w: World)
    requires
        super::lone_fed::run_read(ctx, w),
    ensures
        !ctx.base.search,
        ctx.data.stages == Map::<Text, Seq<Source>>::empty(),
{
}

pub(super) proof fn lemma_lone_plain(ctx: Pages)
    requires
        plain_lines(ctx.query),
        sources_plain(ctx.query),
        ctx.data.stages == Map::<Text, Seq<Source>>::empty(),
        !ctx.base.search,
        !second(ctx.base.env, "yaral:same_event"@),
        forall|v: Text| #[trigger] variables(ctx.query).contains(v) <==> v == "e"@,
        source_of(ctx, "e"@) is Events,
    ensures
        plain_query(ctx),
{
    assert(ctx.data.stages.dom() =~= Set::<Text>::empty());
}

// ---- The theorem
/// The module of a text that is read as the rule gives a run's events the rows that the meaning
/// allows, where its plan gives a table.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_answers<'a, 's>(
    m: means::Module,
    source: Text,
    file: File,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    lie: Lie,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        answers_file(m, source, file, Seq::<ByteSpan>::empty()),
        file.search is None,
        file.rules@.len() == 1,
        ctx.query == file.rules@[0],
        ctx.base.query == source,
        !(m.plans["main"@] is Opaque),
        has_count(),
        is_lone_run(ctx, asked, w, lie, host, kind, id),
    ensures
        table(w, m.plans["main"@], at) matches Ok(out) ==> exists|l: Lowering<'a, 's>|
            names_read(l, ctx.query) && #[trigger] rows_allowed(l, ctx, w, at, out),
        table(w, m.plans["main"@], at) matches Ok(out) ==> each_says_so(ctx, w, at, out),
{
    hide(is_ordinary_rule);
    let query = ctx.query;
    lemma_lone_ordinary(ctx, asked, w, lie, host, kind, id);
    lemma_lone_rule(query, host, kind, id);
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
            lemma_rule_covered(before, query, host, kind, id);
            assert(is_new(before));
            lemma_reads_so(before, end, j, ctx, asked);
            lemma_lone_met(before, end, j, ctx, asked, w, at, lie, id);
        }
    }
    assert(w.env == ctx.base.env && values_typed(ctx)) by {
        reveal(run_gives);
    }
    lemma_rule_answers(m, source, file, Seq::<ByteSpan>::empty(), ctx, asked, w, at);
    if let Ok(out) = table(w, m.plans["main"@], at) {
        let l = choose|l: Lowering<'a, 's>|
            names_read(l, query) && #[trigger] rows_allowed(l, ctx, w, at, out);
        lemma_rows_say(l, ctx, w, at, out, host, kind, id);
    }
}

/// The lowering that is left reads the text that the first one read, by its profile.
proof fn lemma_reads_so<'a, 's>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
)
    requires
        assembled(before, end, j, ctx.query),
        begins_rule(before, ctx.base.query),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        end.session.large().len() == 0,
        has_count(),
    ensures
        reads_text(end, ctx),
{
    hide(is_ordinary_rule);
    hide(super::query::assembled_by);
    let (of, made, read) = choose|
        of: super::whole::Whole<'a, 's>,
        made: Made<'a, 's>,
        read: super::query::Read,
    | #[trigger]
        super::query::assembled_by(before, end, of, made, j, ctx.query, read);
    super::left_so::lemma_leaves_so(before, end, of, made, j, ctx, asked, read);
}

// ---- What it says of a row
/// What a row has under the names of the rule, where `v` is the value of its `count`: the address of
/// the group, the count, and the count with 1 and with 2 added.
pub(super) open spec fn says_so(ctx: Pages, w: World, here: Scope, g: Group, v: Value) -> bool {
    let call = calls_of(ctx.query)[0].1;
    &&& is_group_of(ctx, g)
    &&& is_total(ctx, g.members, call, v)
    &&& gives(w, means::Term::Field("ip"@, None), here, g.values[0])
    &&& gives(w, means::Term::Field("n"@, None), here, v)
    &&& gives(w, means::Term::Field("a"@, None), here, applied(Operator::Add, v, Value::Int(1)))
    &&& gives(w, means::Term::Field("b"@, None), here, applied(Operator::Add, v, Value::Int(2)))
}

/// What the variables of the rule hold in a group.
#[verifier::spinoff_prover]
proof fn lemma_holds_so(
    ctx: Pages,
    g: Group,
    totals: Map<ByteSpan, Value>,
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_lone_rule(ctx.query, host, kind, id),
        counts_once(ctx.query),
        g.values.len() == 1,
        totals_fit(ctx, g.members, totals),
    ensures
        ({
            let v = totals[calls_of(ctx.query)[0].0];
            let held = found_of(ctx, g, totals).asked.held;
            &&& held.contains_key("ip"@) && held["ip"@] == g.values[0]
            &&& held.contains_key("n"@) && held["n"@] == v
            &&& held.contains_key("a"@) && held["a"@] == applied(Operator::Add, v, Value::Int(1))
            &&& held.contains_key("b"@) && held["b"@] == applied(Operator::Add, v, Value::Int(2))
        }),
{
    hide(applied);
    hide(is_total);
    let query = ctx.query;
    let lines = query.outcome@;
    let by = match_by(query);
    let q = group_asked(ctx, g, totals);
    let count = part_in(lines[0]);
    let v = totals[count.at];
    reveal_strlit("ip");
    reveal_strlit("n");
    reveal_strlit("a");
    reveal_strlit("b");
    assert("n"@[0] == 'n' && "a"@[0] == 'a' && "b"@[0] == 'b' && "ip"@.len() == 2);
    reveal_with_fuel(match_held, 2);
    assert(q.held["ip"@] == g.values[0] && q.held.contains_key("ip"@));
    assert(calls_of(query)[0].0 == count.at);
    let (one, two) = (part_in(lines[1]), part_in(lines[2]));
    assert forall|at: ByteSpan| #[trigger] totals.contains_key(at) implies stands_off(one, at)
        && stands_off(two, at) by {
        assert(is_called_at(query, at));
        assert(at == count.at);
    }
    assert(lines.drop_last().drop_last().drop_last() =~= Seq::empty());
    let first = assign_all(q, lines.take(1));
    let second = assign_all(q, lines.take(2));
    assert(lines.take(1).drop_last() =~= Seq::empty());
    assert(lines.take(2).drop_last() =~= lines.take(1));
    assert(lines.drop_last() =~= lines.take(2));
    assert(value(q, count, 0) == v);
    assert(Asked { held: q.held, ..q } == q);
    assert(lines.take(1).last() == lines[0]);
    assert(assignment(lines[0]) == Some(("n"@, count)));
    assert(assign_all(q, lines.take(1).drop_last()) == q.held);
    assert(first == q.held.insert("n"@, v));
    lemma_sum_so(Asked { held: first, ..q }, one, 1, v);
    assert(second == first.insert("a"@, applied(Operator::Add, v, Value::Int(1))));
    lemma_sum_so(Asked { held: second, ..q }, two, 2, v);
    assert(assign_all(q, lines) == second.insert("b"@, applied(Operator::Add, v, Value::Int(2))));
}

/// What `$n + by` is.
proof fn lemma_sum_so(q: Asked, part: Part, by: int, v: Value)
    requires
        is_sum(part, by),
        forall|at: ByteSpan| #[trigger] q.totals.contains_key(at) ==> stands_off(part, at),
        q.held.contains_key("n"@) && q.held["n"@] == v,
    ensures
        value(q, part, 0) == applied(Operator::Add, v, Value::Int(by)),
{
    hide(applied);
    if let Kind::Math(first, rest) = part.is {
        let last = rest@[0].1;
        assert(children(part) =~= seq![*first, last]);
        assert(children(*first) =~= Seq::empty() && children(last) =~= Seq::empty());
        assert forall|at: ByteSpan| #[trigger] q.totals.contains_key(at) implies at != part.at && at
            != first.at && at != last.at by {
            assert(stands_off(children(part)[0], at));
            assert(stands_off(children(part)[1], at));
        }
        lemma_sum_value(q, part, *first, last);
    }
}

/// Whether each row of a table has that ([`says_so`]), of some group and a value of its `count`.
pub(super) open spec fn each_says_so(ctx: Pages, w: World, at: Scope, out: Table) -> bool {
    forall|i: int|
        0 <= i < out.len() ==> exists|g: Group, v: Value| #[trigger]
            says_so(ctx, w, Scope { row: (#[trigger] out[i]).row, ..at }, g, v)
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
    host: Path,
    kind: Path,
    id: Path,
)
    requires
        is_lone_rule(ctx.query, host, kind, id),
        counts_once(ctx.query),
        super::allowed::plain_rule(ctx),
        groups_by_text(ctx),
        names_read(l, ctx.query),
        rows_allowed(l, ctx, w, at, out),
    ensures
        each_says_so(ctx, w, at, out),
{
    hide(is_lone_rule);
    hide(counts_once);
    hide(super::allowed::plain_rule);
    hide(applied);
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
    lemma_names_so(l, query, host, kind, id);
    assert forall|i: int| 0 <= i < out.len() implies exists|g: Group, v: Value| #[trigger]
        says_so(ctx, w, Scope { row: (#[trigger] out[i]).row, ..at }, g, v) by {
        let here = Scope { row: out[i].row, ..at };
        let n = places[i];
        let (g, t) = (groups[n], totals[n]);
        let f = found_of(ctx, g, t);
        assert(met_by(ctx, groups, totals)[i] == f);
        assert(is_group_of(ctx, g));
        assert(totals_fit(ctx, groups[n].members, totals[n]));
        lemma_holds_so(ctx, g, t, host, kind, id);
        assert(fits(l, Ctx::Grouped, f.asked, w, here)) by {
            assert(within(here, at));
        }
        lemma_reads_so_of(l, f.asked, w, here);
        let v = t[calls_of(query)[0].0];
        assert(t.contains_key(calls_of(query)[0].0) && is_total(
            ctx,
            g.members,
            calls_of(query)[0].1,
            v,
        )) by {
            reveal(counts_once);
        }
        assert(says_so(ctx, w, here, g, v));
    }
}

/// The names of the rule are read as columns.
proof fn lemma_names_so(l: Lowering, query: Query, host: Path, kind: Path, id: Path)
    requires
        is_lone_rule(query, host, kind, id),
        names_read(l, query),
    ensures
        result_column(l, "ip"@, Ctx::Grouped),
        result_column(l, "n"@, Ctx::Grouped),
        result_column(l, "a"@, Ctx::Grouped),
        result_column(l, "b"@, Ctx::Grouped),
{
    let lines = query.outcome@;
    assert(super::started::gives_name(lines[0], "n"@));
    assert(super::started::gives_name(lines[1], "a"@));
    assert(super::started::gives_name(lines[2], "b"@));
    assert(super::started::is_named_by(match_by(query)[0], "ip"@));
}

/// Each name that is read as a column gives what it holds.
proof fn lemma_reads_so_of(l: Lowering, q: Asked, w: World, here: Scope)
    requires
        fits(l, Ctx::Grouped, q, w, here),
    ensures
        forall|name: Text| #[trigger]
            result_column(l, name, Ctx::Grouped) ==> gives(
                w,
                means::Term::Field(name, None),
                here,
                held(q, name),
            ),
{
    hide(result_column);
    assert(super::fits::fits_variables(l, Ctx::Grouped, q, w, here));
}

} // verus!
