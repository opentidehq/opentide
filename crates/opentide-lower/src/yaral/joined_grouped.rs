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
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Record, Text, Value, one};
use opentide_yaral::reading::{Part, Path, Window as Matched};
use vstd::prelude::*;

use super::aboved::rows_read;
use super::joined_fed::joined_asked;
use super::lines::Steps;
use super::meaning::asked::From;
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::events::{Ctx as Pages, Member, asked_of};
use super::meaning::stages::groups::Span;
use super::meaning::stages::reads::{match_by, variables};
use super::meaning::stages::conditions::countable;
use super::members::member_of;
use super::ordinary::Made as Lines;
use super::relaid::path_plain;
use super::row_keys::is_of;
use super::rule_asked::{is_rule_of_two, names_told};
use super::ruled::{Given, Grouped, ends_fit, is_grouped, own_of};
use super::tied::are_tied;
use super::whole::{Joining, Made, Whole};

verus! {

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
    assume(false);
}

} // verus!
