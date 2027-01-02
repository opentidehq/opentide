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
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value};
use opentide_yaral::reading::{File, Path, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::allowed::{is_group_of, plain_rule, rows_allowed};
use super::answers::answers_file;
use super::free::groups_by_text;
use super::joined_met::{is_joined_rule, joined_gives};
use super::lone_answers::{has_count, has_time, host_is_text};
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::{Group, window_of};
use super::meaning::stages::outcomes::{calls_of, is_total};
use super::returned::is_ordinary_rule;
use super::spans::Lie;
use super::started::names_read;
use super::zeroed::zeros_typed;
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
    assume(false);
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
    assume(false);
}

} // verus!
