//! The events of a run give a counting rule of one event all that `returned::source_feeds` asks.
//!
//! `returned::source_feeds` is what the theorem of a whole rule (`answers::lemma_rule_answers`) takes
//! of the source: that whatever `assemble` may say that the plan was made of, the events give its
//! input their rows and its `group` what the pages read. Here it is no premise: it is proved
//! ([`lemma_lone_met`]) of each rule of `yaral::lone_grouped` and each run ([`run_gives`]) whose
//! events are plain rows with a time, one address that is a text and one value of the field that is
//! counted. It is proved of no other rule: not of one with several event variables, nor with another
//! `outcome` or `condition`.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::Record;
use opentide_yaral::reading::{Path, Query, Window as Matched};
use vstd::prelude::*;

use super::aboved::lemma_row_picks;
use super::lines::{Steps, are_lines};
use super::lone_fed::{
    event_read, events_read, lemma_lone_fed, lemma_lone_fits, lemma_one_input, lone_asked,
    reads_text, rule_of_one, run_read, starts_fit,
};
use super::lone_grouped::{counts_field, is_there_row, lemma_lone_grouped, member_told, rows_told};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::events::{Ctx as Pages, Member, rows_of, source_of};
use super::meaning::stages::groups::{Span, keeps, nanos};
use super::meaning::stages::reads::variables;
use super::members::{member_of, options_of};
use super::ordinary::Made as Lines;
use super::ordinary::{is_choice, only};
use super::query::{Read, assembled_by, is_read, read_by};
use super::returned::{is_ordinary_rule, source_feeds};
use super::row_keys::is_of;
use super::rule_met::is_rule;
use super::ruled::{Given, Grouped, ends_fit, is_fed, is_fed_so, is_grouped, own_of};
use super::spans::{Lie, lies};
use super::started::{is_new, lemma_groups, lemma_starts};
use super::stood::{all_given, plain_query};
use super::tied::{are_tied, lemma_query_made};
use super::whole::{Joining, Made, Whole};
use super::zeroed::values_typed;
use super::{Ctx, Lowering};
use crate::told::rows::within;
use opentide_yaral::reading::Part;

verus! {

/// Whether a run gives such a rule what it asks: it is what the pages ask with, each of its events
/// is a plain row with what the lines read, an address and a value to count, and its windows are of
/// times that fit.
pub(super) open spec fn run_gives(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    id: Path,
) -> bool {
    &&& run_read(ctx, w)
    &&& source_of(ctx, "e"@) is Events
    &&& events_read(ctx, "e"@)
    &&& rows_told(ctx, id)
    &&& values_typed(ctx)
    &&& lies(ctx.base.env, asked, lie)
    &&& asked.seconds matches Some(n) && nanos(n as int) <= i64::MAX
    &&& starts_fit(ctx, lie)
    &&& ends_fit(ctx)
}

/// What the code made of `match` is what such a rule is asked with.
#[verifier::spinoff_prover]
proof fn lemma_asks_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    lie: Lie,
    id: Path,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        rule_of_one(ctx.query, "e"@),
        run_gives(ctx, asked, w, lie, id),
    ensures
        made.window is Some,
        made.by && made.grouped,
        lone_asked(ctx, asked, w, "e"@, lie, join.l, made.window->0),
{
    super::returned::lemma_left(before, end, of, made, j, ctx, asked, read);
    lemma_groups(before, ctx.query, made.first, read);
}

/// The event of a joined row is one of the run.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_event_told(
    ctx: Pages,
    vars: Seq<opentide_semantics::value::Text>,
    span: Option<Span>,
    m: Member,
    id: Path,
)
    requires
        plain_query(ctx),
        may_lack(ctx.query) == Set::<opentide_semantics::value::Text>::empty(),
        groups_read(ctx.query).len() == 0,
        rule_of_one(ctx.query, "e"@),
        rows_told(ctx, id),
        vars =~= seq!["e"@],
        super::meaning::stages::events::joined(ctx, keeps(ctx, span)).contains(m),
        all_given(ctx, m.picks),
    ensures
        member_told(ctx, m, id),
        is_there_row(ctx, m),
{
    let v = "e"@;
    assert(variables(ctx.query).contains(v));
    super::lone_fed::lemma_vars_one(ctx.query, vars, v);
    lemma_row_picks(ctx, vars, span, m);
    assert(vars[0] == v);
    let keep = keeps(ctx, span);
    let every = super::chosen::all_picks(vars, options_of(ctx, keep));
    let k = choose|k: int| 0 <= k < every.len() && every[k] == m.picks;
    super::chosen::lemma_picks_named(vars, options_of(ctx, keep), k);
    let b = m.picks[v];
    assert(m.picks =~= only(v, b)) by {
        assert forall|u: opentide_semantics::value::Text| #[trigger]
            m.picks.dom().contains(u) implies u == v by {
            assert(vars.to_set().contains(u));
            assert(vars.contains(u));
        }
    }
    assert(is_choice(ctx, only(v, b)));
    assert(only(v, b).dom().contains(v));
    super::by_pivot::lemma_option_row(ctx, v, super::windowed::any_row(), b);
}

/// The events of such a run are given to the joins that the code made of such a rule, and its
/// groups can be asked what stands above them.
#[verifier::spinoff_prover]
proof fn lemma_given_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    at: Scope,
    steps: Steps<'a, 's>,
    parts: Seq<Part>,
    lines: Lines<'a, 's, 'p>,
    join: Joining<'a, 's, 'p>,
    lie: Lie,
    id: Path,
) -> (f: Given)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        rule_of_one(ctx.query, "e"@),
        is_rule(ctx.query),
        counts_field(ctx.query, id),
        run_gives(ctx, asked, w, lie, id),
        are_tied(of, made, ctx.query, steps, parts, lines, join),
    ensures
        is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join),
        is_fed(f, ctx, w, asked, made.window->0, lines, join),
        f.s == at,
{
    let v = "e"@;
    lemma_asks_so(
        before,
        end,
        of,
        made,
        j,
        ctx,
        asked,
        read,
        w,
        steps,
        parts,
        lines,
        join,
        lie,
        id,
    );
    let f = lemma_lone_fed(of, made, steps, parts, lines, join, ctx, asked, w, at, v, lie);
    lemma_lone_fits(f, of, made, steps, parts, lines, join, ctx, asked, w, at, v);
    let own = own_of(f, ctx, lines, join);
    let vars = super::paired::vars_of(join.links);
    assert(vars =~= seq![v]) by {
        super::ruled::lemma_tied_joins(of, made, ctx.query, steps, parts, lines, join);
        lemma_one_input(ctx.query, lines, join, v);
    }
    assert forall|row: Record, span: Option<Span>, mem: Member|
        #![trigger is_of(ctx, own, row, span, mem)]
        is_of(ctx, own, row, span, mem) implies member_told(ctx, mem, id) && is_there_row(
        ctx,
        mem,
    ) by {
        lemma_event_told(ctx, vars, span, mem, id);
    }
    lemma_lone_grouped(f, of, made, steps, parts, lines, join, ctx, asked, w, at, id);
    f
}

/// Such a run gives such a rule its rows and its groups, whatever the plan was made of.
#[verifier::spinoff_prover]
proof fn lemma_fed_so<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    of: Whole<'a, 's>,
    made: Made<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    read: Read<'p>,
    w: World,
    at: Scope,
    lie: Lie,
    id: Path,
)
    requires
        assembled_by(before, end, of, made, j, ctx.query, read),
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        rule_of_one(ctx.query, "e"@),
        is_rule(ctx.query),
        counts_field(ctx.query, id),
        run_gives(ctx, asked, w, lie, id),
    ensures
        is_fed_so(of, made, ctx, asked, w, at),
{
    hide(are_tied);
    hide(is_grouped);
    hide(is_fed);
    assert forall|
        steps: Steps<'a, 's>,
        parts: Seq<Part>,
        lines: Lines<'a, 's, 'p>,
        join: Joining<'a, 's, 'p>,
    | #[trigger]
        are_tied(of, made, ctx.query, steps, parts, lines, join) implies exists|
        f: Given,
        g: Grouped,
    | #[trigger]
        is_grouped(g, f, ctx, w, at, of, made, steps, lines, join) && is_fed(
            f,
            ctx,
            w,
            asked,
            made.window->0,
            lines,
            join,
        ) && within(at, f.s) by {
        let f = lemma_given_so(
            before,
            end,
            of,
            made,
            j,
            ctx,
            asked,
            read,
            w,
            at,
            steps,
            parts,
            lines,
            join,
            lie,
            id,
        );
        assert(is_grouped(Grouped { m: 1 }, f, ctx, w, at, of, made, steps, lines, join));
    }
}

/// So the premise of the source is met by each such rule and each such run.
pub(super) proof fn lemma_lone_met<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
    ctx: Pages,
    asked: Matched,
    w: World,
    at: Scope,
    lie: Lie,
    id: Path,
)
    requires
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        rule_of_one(ctx.query, "e"@),
        is_rule(ctx.query),
        counts_field(ctx.query, id),
        run_gives(ctx, asked, w, lie, id),
    ensures
        source_feeds(before, end, j, ctx, asked, w, at),
{
    hide(is_fed_so);
    assert forall|of: Whole<'a, 's>, made: Made<'a, 's>, read: Read<'p>| #[trigger]
        assembled_by(before, end, of, made, j, ctx.query, read) implies is_fed_so(
        of,
        made,
        ctx,
        asked,
        w,
        at,
    ) by {
        lemma_fed_so(before, end, of, made, j, ctx, asked, read, w, at, lie, id);
    }
}

} // verus!
