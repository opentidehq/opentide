//! What a run gives the inputs of a rule with several event variables.
//!
//! `yaral::lone_fed` says it of a rule of one variable. Here each variable of the rule is one of
//! events ([`joined_asked`]), and the code joins them by the placeholders that they share. What is
//! proved ([`lemma_joined_fed`]): over a run whose table of events is the one that the query is asked
//! of, where each event has what the lines about its variable read of it (`lone_fed::events_read`),
//! the source gives every input its rows (`ruled::is_fed_joined`), and each joined row fits what is
//! asked of its events (`aboved::rows_read`). Nothing of the lowering is asked but that it reads the
//! text of the query by YARA-L's profile.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use opentide_yaral::reading::{Part, Query, Window as Matched};
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, lemma_len_subset, set_int_range};

use super::Lowering;
use super::aboved::{lemma_row_given, lemma_row_picks, read_below, rows_read, widest};
use super::by_window::{all_panes, lemma_paned_held};
use super::carried::{carries, lemma_carries_alike};
use super::entire::own_in;
use super::expr::ready;
use super::fed::{Fed, input_right, names_right, source_stored};
use super::fits::{has_own, input_of, widens};
use super::handing::has_values;
use super::joins::{
    detections_at, events_at, in_blocks, input_over, is_source_of, joined_as, names_of_bound,
    plan_of,
};
use super::joint::named_apart;
use super::laid_fits::run_fits;
use super::lines::Steps;
use super::linked::{
    Chained, Said, all_told, given_apart, held_of, input_at, inputs_at, pivot_first, placed,
    plain_inputs, sides_told, times_told, wheres_told,
};
use super::lone_fed::{
    events_read, lemma_all_lowerings, lemma_fed_one, lemma_input_variable, lemma_lists_ready,
    lemma_rows_narrow, lemma_windowed_reads, lemma_windows_given, lemma_written, lone_reads,
    one_asked, reads_text, rule_of_events, run_read, starts_fit,
};
use super::match_held::{is_valued, lists_names};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of, source_of};
use super::meaning::stages::groups::{Span, nanos, window_of};
use super::meaning::stages::reads::{match_by, variables};
use super::members::member_of;
use super::ordinary::{Made as Lines, lines_ready, ordinary_lines, paned_else, rows_fit, var_of};
use super::paired::vars_of;
use super::query::{Events, Window};
use super::read_rows::reads_over;
use super::read_vars::lists_plain;
use super::relaid::{is_laid, reading, reads_plainly};
use super::row_keys::is_of;
use super::ruled::{Given, inputs_stored, is_fed_joined, own_of};
use super::spans::{Lie, lies};
use super::started::{joins_some, names_plain, starts_plainly};
use super::stood::{all_given, is_joined, plain_query};
use super::tied::{are_named, are_tied, fed_with, feds_made, lemma_tied_grown};
use super::whole::{Joining, Made, Whole};
use super::windowed::{any_row, clocked, feeds_paned};
use super::zeroed::{values_plain, values_typed};
use crate::form::{Predicate, Term};
use crate::told::rows::within;
use crate::told::second;

verus! {

/// What is asked of the query, of the run and of the lowering for the inputs: each variable is one of
/// events, and the lines about it read plain fields of them, each there on every event.
pub(super) open spec fn joined_asked(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    l: Lowering,
    window: Window,
) -> bool {
    &&& plain_query(ctx)
    &&& ordinary_lines(ctx.query)
    &&& joins_some(ctx.query)
    &&& lists_plain(ctx.query)
    &&& names_plain(ctx.query)
    &&& starts_plainly(ctx.query)
    &&& values_plain(ctx)
    &&& values_typed(ctx)
    &&& may_lack(ctx.query) == Set::<Text>::empty()
    &&& groups_read(ctx.query).len() == 0
    &&& window_of(ctx.query) == Some(asked)
    &&& rule_of_events(ctx.query)
    &&& forall|v: Text| #[trigger]
        variables(ctx.query).contains(v) ==> source_of(ctx, v) is Events && events_read(ctx, v)
    &&& run_read(ctx, w)
    &&& starts_fit(ctx, lie)
    &&& lies(ctx.base.env, asked, lie)
    &&& reads_text(l, ctx)
    &&& in_blocks(window)
    &&& asked.seconds == Some(window.seconds)
    &&& lie.hop == (window.kind is Hop)
    &&& nanos(window.seconds as int) <= i64::MAX
}

/// Joins that take each of as many inputs as there are of them take none twice.
proof fn lemma_each_once(chain: Chained, n: int)
    requires
        chain.len() == n,
        n <= usize::MAX,
        forall|k: usize| k < n ==> #[trigger] is_joined(chain, k),
    ensures
        forall|a: int, b: int|
            0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
{
    let at = chain.map_values(|c: (usize, Vec<Predicate>)| c.0 as int);
    let all = set_int_range(0, n);
    lemma_int_range(0, n);
    assert forall|i: int| #[trigger] all.contains(i) implies at.to_set().contains(i) by {
        let k = i as usize;
        assert(is_joined(chain, k));
        let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == k;
        assert(at[a] == i);
        assert(at.contains(i));
    }
    lemma_len_subset(all, at.to_set());
    at.lemma_cardinality_of_set();
    at.lemma_no_dup_set_cardinality();
    assert forall|a: int, b: int| 0 <= a < chain.len() && 0 <= b < chain.len() && a != b implies (
    #[trigger] chain[a]).0 != (#[trigger] chain[b]).0 by {
        assert(at[a] != at[b]);
    }
}

/// What the lowerings of such a rule have of each input.
#[verifier::spinoff_prover]
proof fn lemma_joined_lowered(
    of: Whole,
    made: Made,
    steps: Steps,
    parts: Seq<Part>,
    lines: Lines,
    join: Joining,
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
    ensures
        ({
            let wide = read_below(made, join);
            &&& widens(lines.l, wide)
            &&& wide.inputs == join.l.inputs
            &&& wide.placeholders == join.l.placeholders
            &&& run_fits(wide, ctx, w)
            &&& join.l.inputs@.len() == lines.was.inputs@.len()
            &&& lines.l.inputs@.len() == lines.was.inputs@.len()
            &&& lines.was.inputs@.len() <= usize::MAX
            &&& !lines.l.search
            &&& !join.l.search
            &&& widens(widest(made, join), wide)
        }),
        forall|i: int|
            #![trigger join.l.inputs@[i]]
            0 <= i < join.l.inputs@.len() ==> {
                let (wide, v) = (read_below(made, join), var_of(lines, i));
                &&& join.l.inputs@[i].var@ == v
                &&& join.l.inputs@[i].shown@ == super::started::shown_as(v)
                &&& join.l.inputs@[i].source is Events
                &&& variables(ctx.query).contains(v)
                &&& is_laid(join.l.inputs@[i], reading(ctx.query))
                &&& input_of(lines.l, v) == Some(i)
                &&& lines.l.inputs@[i].source is Events
            },
{
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    assert(ctx.query.matched@.len() <= 1) by {
        assert(reads_plainly(ctx.query));
    }
    assert forall|i: int| 0 <= i < lines.was.inputs@.len() implies variables(ctx.query).contains(
        (#[trigger] lines.was.inputs@[i]).var@,
    ) by {
        lemma_input_variable(ctx.query, lines, join, i);
    }
    lemma_all_lowerings(of, made, steps, parts, lines, join, ctx, w);
    lemma_tied_grown(of, made, ctx.query, steps, parts, lines, join);
    let wide = read_below(made, join);
    assert(join.l.search == made.last.search && made.last.search == made.first.search);
    assert(join.l.session.large().len() >= made.first.session.large().len());
    assert(widens(widest(made, join), wide));
}

/// Whether a source is that of the input of a join, and the plan of the join is that of the rows
/// of the input in the windows of `match`.
spec fn joined_base(
    lines: Lines,
    join: Joining,
    ctx: Pages,
    w: World,
    at: Scope,
    lie: Lie,
    window: Window,
    a: int,
    base: formal::Json,
) -> bool {
    let i = join.chain[a].0 as int;
    let f = fed_with(lines, join.l, ctx, i, lone_reads(join, ctx, w, at, i, base));
    &&& is_source_of(join.l, i, base)
    &&& feeds_paned(f, Some(lie), window.seconds as int, join.links[a].plan)
}

/// Each join has such a source.
#[verifier::spinoff_prover]
proof fn lemma_joined_base(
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
    lie: Lie,
    a: int,
) -> (base: formal::Json)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
        1 < join.links.len(),
        0 <= a < join.links.len(),
    ensures
        joined_base(lines, join, ctx, w, at, lie, made.window->0, a, base),
{
    let window = made.window->0;
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_joined_lowered(of, made, steps, parts, lines, join, ctx, asked, w, lie);
    let i = join.chain[a].0 as int;
    let plan = join.links[a].plan;
    assert(i < lines.was.inputs@.len());
    let one = join.l.inputs@[i];
    assert(one.source is Events);
    assert(plan_of(join.l, join.last, Some(window), i, plan)) by {
        assert(joined_as(join.l, join.last, Some(window), join.chain, join.links));
        let link = join.links[a];
        assert(plan_of(join.l, join.last, Some(window), join.chain[a].0 as int, link.plan));
    }
    let (mid, below, mark, names) = choose|
        mid: formal::Json,
        below: formal::Json,
        mark: Option<(String, Term)>,
        names: Seq<String>,
    |
        #![trigger carries(one, plan, mid, mark, names), input_over(join.l, join.last, Some(window), i, mid, below)]
        carries(one, plan, mid, mark, names) && input_over(
            join.l,
            join.last,
            Some(window),
            i,
            mid,
            below,
        ) && names_of_bound(names, join.last.bound@[i]@) && (has_own(one.source) ==> mark is None);
    let base = below;
    let like = lone_reads(join, ctx, w, at, i, base);
    let f = fed_with(lines, join.l, ctx, i, like);
    lemma_written(lines, join, ctx, i, like);
    let under = lemma_windowed_reads(join, window, lie, i, mid, base, f);
    assert(f.names.len() == names.len() && forall|k: int|
        0 <= k < names.len() ==> (#[trigger] names[k])@ == f.names[k]@) by {
        assert(lines.last.bound == lines.now.bound);
    }
    lemma_carries_alike(one, plan, mid, mark, names, f.names);
    assert(f.mark == mark);
    assert(f.reads.input == one);
    assert(carries(f.reads.input, plan, mid, f.mark, f.names) && reads_over(
        f.reads.input,
        under,
        f.base,
        f.reads.bound,
        f.tests,
    ));
    base
}

/// Each join has what the theorem asks of its input alone.
#[verifier::spinoff_prover]
proof fn lemma_joined_one(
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
    lie: Lie,
    a: int,
    base: formal::Json,
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
        1 < join.links.len(),
        0 <= a < join.links.len(),
        joined_base(lines, join, ctx, w, at, lie, made.window->0, a, base),
    ensures
        ({
            let (i, v) = (join.chain[a].0 as int, vars_of(join.links)[a]);
            let f = fed_with(lines, join.l, ctx, i, lone_reads(join, ctx, w, at, i, base));
            &&& has_values(f)
            &&& source_stored(join.l, i, ctx, any_row(), v, f)
            &&& input_right(ctx, v, f.reads)
            &&& names_right(f)
            &&& rows_fit(lines, ctx, i, f.reads)
            &&& rows_fit(Lines { l: widest(made, join), ..lines }, ctx, i, f.reads)
            &&& lines_ready(lines, ctx, i, f.reads)
            &&& clocked(ctx, join.links[a].var, f, Some(lie))
            &&& f.reads.world == w
            &&& f.reads.at == at
            &&& f.reads.input == input_at(join.l, join.chain, a)
            &&& events_at(join.l, i)
        }),
{
    super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
    lemma_joined_lowered(of, made, steps, parts, lines, join, ctx, asked, w, lie);
    let i = join.chain[a].0 as int;
    let v = vars_of(join.links)[a];
    assert(i < lines.was.inputs@.len() && v == var_of(lines, i));
    assert(join.l.inputs@[i].var@ == v);
    let like = lone_reads(join, ctx, w, at, i, base);
    let f = fed_with(lines, join.l, ctx, i, like);
    super::tied::lemma_fed_with(lines, join.l, ctx, i, like);
    assert(source_of(ctx, v) is Events && events_read(ctx, v));
    assert(ctx.query.setup@.len() == 0 && ctx.query.matched@.len() <= 1) by {
        assert(reads_plainly(ctx.query));
    }
    let wide = read_below(made, join);
    assert(one_asked(lines, join.l, wide, ctx, w, v, lie, i, f));
    lemma_fed_one(lines, join.l, wide, ctx, w, v, lie, i, f);
    assert(Lines { l: wide, ..Lines { l: widest(made, join), ..lines } } == (Lines {
        l: wide,
        ..lines
    }));
    lemma_rows_narrow(Lines { l: widest(made, join), ..lines }, wide, ctx, i, f.reads);
}

/// What the joins ask of the inputs together is so of such a rule.
#[verifier::spinoff_prover]
proof fn lemma_joined_told(
    l: Lowering,
    events: Events,
    window: Window,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    x: Said,
)
    requires
        1 < l.inputs@.len(),
        chain.len() == l.inputs@.len(),
        forall|a: int|
            0 <= a < chain.len() ==> (#[trigger] chain[a]).0 < l.inputs@.len() && chain[a].1@.len()
                == 0,
        forall|a: int, b: int|
            0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
        vars.len() == chain.len(),
        vars.no_duplicates(),
        forall|i: int| 0 <= i < l.inputs@.len() ==> (#[trigger] l.inputs@[i]).source is Events,
        in_blocks(window),
        l.profile.says().language == "yaral"@,
        !l.search,
        !second(w.env, "yaral:same_event"@),
        events.pairs@.len() == 0,
        feds.len() == chain.len(),
        forall|a: int| 0 <= a < feds.len() ==> placed(l, chain, a, #[trigger] feds[a]),
        x.held == held_of(l, feds),
        given_apart(l),
        named_apart(inputs_at(l, chain)),
    ensures
        all_told(l, events, Some(window), chain, vars, w, s, all_panes(feds, panes), x),
{
    let own = all_panes(feds, panes);
    lemma_paned_held(l, chain, feds, panes, x);
    assert(plain_inputs(l)) by {
        assert forall|i: int| 0 <= i < l.inputs@.len() implies events_at(l, i) || (
        #[trigger] l.inputs@[i]).source is Table by {
            assert(l.inputs@[i].source is Events);
        }
    }
    assert(pivot_first(l, Some(window), chain));
    assert forall|i: int| 0 <= i < chain.len() implies !detections_at(
        l,
        (#[trigger] chain[i]).0 as int,
    ) by {
        assert(l.inputs@[chain[i].0 as int].source is Events);
    }
    assert(sides_told(l, events, chain, w, s, own, x));
    assert(wheres_told(chain, vars, w, s, own, x));
    assert(times_told(l, Some(window), chain, own, x));
}

/// The inputs of such a rule are given by the run what the pages read of their events, and each
/// joined row fits what is asked of its events.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_fed(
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
    lie: Lie,
) -> (f: Given)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, lie, join.l, made.window->0),
        1 < join.links.len(),
    ensures
        is_fed_joined(f, ctx, w, asked, made.window->0, lines, join),
        rows_read(f, ctx, w, at, made, lines, join),
        f.s == at,
        f.lie == lie,
{
    let window = made.window->0;
    let query = ctx.query;
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    lemma_joined_lowered(of, made, steps, parts, lines, join, ctx, asked, w, lie);
    assert(query.matched@.len() <= 1) by {
        assert(reads_plainly(query));
    }
    super::read_vars::lemma_all_vars(query, lines, join);
    let n = join.links.len() as int;
    let (chain, vars) = (join.chain, vars_of(join.links));
    assert(lines.was.inputs@.len() == n && lines.was.inputs@.len() <= usize::MAX) by {
        reveal(are_named);
    }
    lemma_each_once(chain, n);
    assert(vars.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < vars.len() && 0 <= b < vars.len() && a != b implies vars[a] != vars[b] by {
            let (i, j) = (chain[a].0 as int, chain[b].0 as int);
            assert(vars[a] == var_of(lines, i) && vars[b] == var_of(lines, j));
            assert(i != j);
            assert(super::started::inputs_differ(lines.was.inputs@)) by {
                reveal(are_named);
            }
        }
    }
    let bases = |a: int|
        choose|base: formal::Json| joined_base(lines, join, ctx, w, at, lie, window, a, base);
    let given = Seq::new(
        n as nat,
        |a: int| lone_reads(join, ctx, w, at, chain[a].0 as int, bases(a)),
    );
    let feds = feds_made(lines, ctx, join, given);
    assert(feds.len() == n);
    assert forall|a: int| 0 <= a < n implies {
        let (i, v, f) = (chain[a].0 as int, vars[a], #[trigger] feds[a]);
        &&& has_values(f)
        &&& source_stored(join.l, i, ctx, any_row(), v, f)
        &&& input_right(ctx, v, f.reads)
        &&& names_right(f)
        &&& rows_fit(lines, ctx, i, f.reads)
        &&& rows_fit(Lines { l: widest(made, join), ..lines }, ctx, i, f.reads)
        &&& lines_ready(lines, ctx, i, f.reads)
        &&& feeds_paned(f, Some(lie), window.seconds as int, join.links[a].plan)
        &&& clocked(ctx, join.links[a].var, f, Some(lie))
        &&& f.reads.world == w
        &&& f.reads.at == at
        &&& f.reads.input == input_at(join.l, chain, a)
        &&& events_at(join.l, i)
    } by {
        let one = lemma_joined_base(of, made, steps, parts, lines, join, ctx, asked, w, at, lie, a);
        assert(joined_base(lines, join, ctx, w, at, lie, window, a, bases(a)));
        lemma_joined_one(of, made, steps, parts, lines, join, ctx, asked, w, at, lie, a, bases(a));
        assert(feds[a] == fed_with(lines, join.l, ctx, chain[a].0 as int, given[a]));
    }
    super::ruled::lemma_all_placed(ctx, lines, join, given);
    let x = Said { held: held_of(join.l, feds), ..arbitrary() };
    let panes = Seq::new(n as nat, |a: int| Some(lie));
    let f = Given { s: at, x, lie, given, panes, k: 0 };
    assert forall|v: Text| #[trigger] variables(query).contains(v) implies vars.contains(v)
        && events_read(ctx, v) by {
        assert(variables(query).to_set().contains(v));
        assert(vars.to_set().contains(v));
    }
    lemma_windows_given(ctx, asked, vars);
    assert(inputs_stored(lines, join.l, ctx, any_row(), chain, vars, feds));
    assert(paned_else(join.l, chain, window, w, at, ctx, asked, lie, join.links, feds, panes)) by {
        assert forall|i: int| 0 <= i < n implies {
            &&& feeds_paned(#[trigger] feds[i], panes[i], window.seconds as int, join.links[i].plan)
            &&& clocked(ctx, join.links[i].var, feds[i], panes[i])
            &&& feds[i].reads.world == w
            &&& feds[i].reads.at == at
            &&& feds[i].reads.input == input_at(join.l, chain, i)
            &&& panes[i] == if events_at(join.l, chain[i].0 as int) {
                Some(lie)
            } else {
                None
            }
        } by {}
    }
    if given_apart(join.l) && named_apart(inputs_at(join.l, chain)) {
        assert forall|i: int| 0 <= i < join.l.inputs@.len() implies (
        #[trigger] join.l.inputs@[i]).source is Events by {}
        super::ordinary::lemma_no_pairs(lines, query);
        assert(!second(w.env, "yaral:same_event"@));
        lemma_joined_told(join.l, lines.last, window, chain, vars, w, at, feds, panes, x);
    }
    assert forall|a: int| 0 <= a < feds.len() implies has_values(#[trigger] feds[a]) by {}
    assert(is_fed_joined(f, ctx, w, asked, window, lines, join));
    assert(rows_read(f, ctx, w, at, made, lines, join)) by {
        let l = Lowering { rows: false, ..made.first };
        let by = match_by(query);
        assert forall|here: Scope, span: Option<Span>, m: Member|
            within(here, at) && #[trigger] is_of(
                ctx,
                own_in(ctx, vars, feds, panes),
                here.row,
                span,
                m,
            ) implies {
            &&& forall|k: int|
                0 <= k < by.len() ==> ready(
                    l,
                    super::Ctx::Above,
                    asked_of(ctx, m),
                    #[trigger] by[k],
                    0,
                )
            &&& lists_names(ctx.query) || is_valued(ctx, span, m)
        } by {
            lemma_lists_ready(of, made, steps, parts, lines, join, ctx, m);
        }
    }
    f
}

/// A joined row is that of a member in a window, each of whose variables has one of the run's events
/// with what its lines read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_members(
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
)
    requires
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        made.window is Some,
        joined_asked(ctx, asked, w, f.lie, join.l, made.window->0),
        1 < join.links.len(),
        is_fed_joined(f, ctx, w, asked, made.window->0, lines, join),
    ensures
        forall|row: Record, span: Option<Span>, mem: Member|
            #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> span is Some && all_given(
                ctx,
                mem.picks,
            ) && mem == member_of(ctx, mem.picks),
{
    let window = made.window->0;
    let query = ctx.query;
    super::ruled::lemma_tied_joins(of, made, query, steps, parts, lines, join);
    assert(query.matched@.len() <= 1) by {
        assert(reads_plainly(query));
    }
    super::read_vars::lemma_all_vars(query, lines, join);
    let (chain, vars) = (join.chain, vars_of(join.links));
    let n = join.links.len() as int;
    assert(lines.was.inputs@.len() == n && lines.was.inputs@.len() <= usize::MAX
        && super::started::inputs_differ(lines.was.inputs@)) by {
        reveal(are_named);
    }
    lemma_each_once(chain, n);
    assert(vars.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < vars.len() && 0 <= b < vars.len() && a != b implies vars[a] != vars[b] by {
            let (i, j) = (chain[a].0 as int, chain[b].0 as int);
            assert(vars[a] == var_of(lines, i) && vars[b] == var_of(lines, j));
            assert(i != j);
        }
    }
    assert forall|row: Record, span: Option<Span>, mem: Member|
        #![trigger is_of(ctx, own_of(f, ctx, lines, join), row, span, mem)]
        is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) implies span is Some && all_given(
        ctx,
        mem.picks,
    ) && mem == member_of(ctx, mem.picks) by {
        lemma_row_picks(ctx, vars, span, mem);
        lemma_row_given(ctx, asked, vars, span, mem.picks);
    }
}

} // verus!
