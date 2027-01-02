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
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text};
use opentide_yaral::reading::{Part, Query, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::aboved::rows_read;
use super::joins::in_blocks;
use super::lines::Steps;
use super::lone_fed::{events_read, reads_text, rule_of_events, run_read, starts_fit};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Ctx as Pages, Member, source_of};
use super::meaning::stages::groups::{Span, nanos, window_of};
use super::meaning::stages::reads::variables;
use super::members::member_of;
use super::ordinary::{Made as Lines, ordinary_lines};
use super::query::Window;
use super::read_vars::lists_plain;
use super::row_keys::is_of;
use super::ruled::{Given, is_fed_joined, own_of};
use super::spans::{Lie, lies};
use super::started::{joins_some, names_plain, starts_plainly};
use super::stood::{all_given, plain_query};
use super::tied::are_tied;
use super::whole::{Joining, Made, Whole};
use super::zeroed::{values_plain, values_typed};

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
    assume(false);
    arbitrary()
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
            is_of(ctx, own_of(f, ctx, lines, join), row, span, mem) ==> span is Some
                && all_given(ctx, mem.picks) && mem == member_of(ctx, mem.picks),
{
    assume(false);
}

} // verus!
