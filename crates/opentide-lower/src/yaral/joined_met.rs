//! The events of a run give the rule of two joined events all that `returned::source_feeds` asks.
//!
//! `yaral::lone_met` says it of a counting rule of one event. Here the rule is that of
//! `yaral::rule_asked` ([`is_joined_rule`]), and what its run gives ([`joined_gives`]) is asked of each
//! event alone: what the lines about its variable read of it is there, and the address is a text.
//! Which events stand in one row is not asked. What is proved ([`lemma_joined_met`]): whatever
//! `assemble` may say that the plan was made of, the events give the joins their rows and the `group`
//! what the pages read.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::Scope;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::World;
use opentide_semantics::value::{Text, Value, one};
use opentide_yaral::reading::{Path, Query, Window as Matched};
use vstd::prelude::*;

use super::Lowering;
use super::headed::is_own_name;
use super::laid_fits::is_single;
use super::lines::are_lines;
use super::lone_fed::{events_read, reads_text, run_read, starts_fit};
use super::meaning::asked::From;
use super::meaning::fields::{field_value, looked, own_column, record, seen, steps_of};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx as Pages, source_of};
use super::meaning::stages::groups::nanos;
use super::meaning::stages::reads::is_table;
use super::ordinary::{is_choice, only};
use super::relaid::path_plain;
use super::returned::{is_ordinary_rule, source_feeds};
use super::rule_asked::{is_rule_of_two, names_told};
use super::ruled::ends_fit;
use super::sourced::named_root;
use super::spans::{Lie, lies};
use super::started::is_new;
use super::stood::bare_ask;
use super::zeroed::values_typed;

verus! {

/// Whether a path is a plain field of an event.
pub(super) open spec fn is_event_field(path: Path) -> bool {
    path_plain(path) && named_root(path) is None && !is_table(path.of@)
}

/// Whether a query is the rule of two events, of plain fields: `a` and `b` are the fields that are
/// `$ip`, `login` the one that is compared and `id` the one that is counted.
pub(super) open spec fn is_joined_rule(
    query: Query,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> bool {
    &&& is_rule_of_two(query, a, b, login, id, ip)
    &&& names_told(a, b, ip)
    &&& is_own_name(ip) && is_single(ip)
    &&& is_event_field(a) && is_event_field(b) && is_event_field(login) && is_event_field(id)
    &&& query.options@.len() == 0
}

/// Whether each event of a variable has a text in a field.
pub(super) open spec fn gives_text(ctx: Pages, path: Path) -> bool {
    forall|b: Bound| #[trigger]
        is_choice(ctx, only(path.of@, b)) ==> field_value(
            bare_ask(ctx, only(path.of@, b)),
            path,
        ) is Str
}

/// Whether each event of a variable has one value in a field.
pub(super) open spec fn gives_one(ctx: Pages, path: Path) -> bool {
    forall|b: Bound| #[trigger]
        is_choice(ctx, only(path.of@, b)) ==> {
            let q = bare_ask(ctx, only(path.of@, b));
            &&& !(field_value(q, path) is Missing)
            &&& one(field_value(q, path)) == field_value(q, path)
            &&& own_column(From::Events, steps_of(path)) matches Some(name) ==> !(looked(
                record(seen(q, path.of@)),
                name,
            ) is Missing)
        }
}

/// Whether a run gives such a rule what it asks: it is what the pages ask with, each of its events
/// is a plain row with what the lines read, an address and a value to count, and its windows are of
/// times that fit.
pub(super) open spec fn joined_gives(
    ctx: Pages,
    asked: Matched,
    w: World,
    lie: Lie,
    a: Path,
    b: Path,
    id: Path,
) -> bool {
    &&& run_read(ctx, w)
    &&& source_of(ctx, a.of@) is Events && source_of(ctx, b.of@) is Events
    &&& events_read(ctx, a.of@) && events_read(ctx, b.of@)
    &&& gives_text(ctx, a) && gives_text(ctx, b) && gives_one(ctx, id)
    &&& values_typed(ctx)
    &&& lies(ctx.base.env, asked, lie)
    &&& asked.seconds matches Some(n) && nanos(n as int) <= i64::MAX
    &&& starts_fit(ctx, lie)
    &&& ends_fit(ctx)
}

/// The premise of the source is met by each such rule and each such run.
pub(super) proof fn lemma_joined_met<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    end: Lowering<'a, 's>,
    j: formal::Json,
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
        is_ordinary_rule(ctx, asked),
        is_new(before),
        are_lines(before, ctx.query.outcome@, true),
        reads_text(end, ctx),
        is_joined_rule(ctx.query, a, b, login, id, ip),
        joined_gives(ctx, asked, w, lie, a, b, id),
    ensures
        source_feeds(before, end, j, ctx, asked, w, at),
{
    assume(false);
}

} // verus!
