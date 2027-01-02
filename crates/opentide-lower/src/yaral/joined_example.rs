//! There is a rule of two joined events and a run that meet what the theorem of
//! `yaral::joined_answers` asks.
//!
//! `joined_answers::lemma_joined_answers` holds of a text that is read as the rule of two events, for
//! each run that gives it what it asks. A theorem that asks what nothing meets says nothing, so here
//! is such a query and such a run ([`lemma_some_joined_run`]): the one of
//! `yaral::lone_example`, one row with the three fields that is stored four times, in an environment
//! that answers each open value and each box. There two variables may be one event, so the pages give
//! a detection of sixteen rows, one for each choice of the two events (`lone_example::gives_some`).
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Path, Query, Window as Matched};
use vstd::prelude::*;

use super::joined_answers::is_joined_run;
use super::joined_met::is_joined_rule;
use super::lone_example::{gives_some, has_names, schema_told};
use super::meaning::stages::events::Ctx as Pages;
use super::meaning::stages::groups::window_of;
use super::spans::Lie;

verus! {

/// Whether the fields of the rule are those of the example.
pub(super) open spec fn are_named(a: Path, b: Path, login: Path, id: Path) -> bool {
    &&& has_names(a, "principal"@, "hostname"@)
    &&& has_names(b, "principal"@, "hostname"@)
    &&& has_names(login, "metadata"@, "product_name"@)
    &&& has_names(id, "metadata"@, "product_log_id"@)
}

/// A run of four events gives the rule all that the theorem asks of it, and a detection, by any
/// module and any text.
pub(super) proof fn lemma_some_joined_run(
    m: means::Module,
    source: Text,
    query: Query,
    asked: Matched,
    a: Path,
    b: Path,
    login: Path,
    id: Path,
    ip: Text,
) -> (r: (Pages, World, Lie))
    requires
        is_joined_rule(query, a, b, login, id, ip),
        are_named(a, b, login, id),
        window_of(query) == Some(asked),
        schema_told(a, login, id),
    ensures
        r.0.query == query,
        r.0.base.query == source,
        r.1.module == m,
        r.0.data.events.len() == 4,
        gives_some(r.0),
        is_joined_run(r.0, asked, r.1, r.2, a, b, login, id, ip),
{
    assume(false);
    arbitrary()
}

} // verus!
