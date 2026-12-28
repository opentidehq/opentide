//! What the commands that bring rows from elsewhere give: `append`, `join`,
//! `multisearch`, `lookup`, `inputlookup`, `makeresults`, and the commands that write
//! the rows somewhere (`outputlookup`, `collect` and the others of their row in
//! `commands.toml`). Also what a subsearch gives a condition of `search`
//! ([`subsearch_rows`], [`subsearch_columns`]).
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]). The table that a stage's subsearch gives is `sub`, from
//! [`super::pipeline`] over the same events ([`super::ran`]); where the plain tree has
//! no pipeline for it, `sub` is any table. A form of a command that this file does not
//! say is a box: [`boxed`](super::boxed), and [`stops`] holds of it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text};
use vstd::prelude::*;

verus! {

// TEMP(spl): said by T5c
/// `append`, with the table its subsearch gives.
pub(in crate::spl) uninterp spec fn append_command(
    s: Searched,
    of: plain::Stage,
    pipeline: Option<plain::Pipeline>,
    sub: Flow,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// `join`, with the fields it names and the table its subsearch gives.
pub(in crate::spl) uninterp spec fn join_command(
    s: Searched,
    of: plain::Stage,
    pipeline: Option<plain::Pipeline>,
    fields: Vec<String>,
    sub: Flow,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// `multisearch`, with the table each of its subsearches gives.
pub(in crate::spl) uninterp spec fn multisearch_command(
    s: Searched,
    of: plain::Stage,
    parts: Option<Vec<Option<plain::Pipeline>>>,
    subs: Seq<Flow>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// `lookup`.
pub(in crate::spl) uninterp spec fn lookup_command(
    s: Searched,
    of: plain::Stage,
    lookup: Option<plain::Lookup>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// `inputlookup` that begins its pipeline.
pub(in crate::spl) uninterp spec fn inputlookup_command(
    s: Searched,
    of: plain::Stage,
    input: Option<plain::Inputlookup>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// `makeresults`; `more` says that something but options stands after it.
pub(in crate::spl) uninterp spec fn makeresults_command(
    s: Searched,
    of: plain::Stage,
    more: bool,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// A command that writes the rows somewhere: `outputlookup`, `outputcsv`, `collect`,
/// `summaryindex`, `sumindex`, `stash` and `sendemail`.
pub(in crate::spl) uninterp spec fn writes_command(
    s: Searched,
    of: plain::Stage,
    writes: plain::Writes,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5c
/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box, and where Splunk refuses it.
pub(in crate::spl) uninterp spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool;

// ---- A subsearch in a condition of `search`
// TEMP(spl): said by T5c
/// The rows that `[ … ]` gives a condition of `search`, in their order: what its
/// pipeline gives over the search's events. It does not depend on the row the
/// condition is asked of. `terms::results` is to become this.
pub(in crate::spl) uninterp spec fn subsearch_rows(s: Searched, of: plain::Pipeline) -> Seq<Record>;

// TEMP(spl): said by T5c
/// The names of the columns `[ … ]` gives, as a search names them, where the search
/// says them; none where it does not. `terms::columns_said` is to become this.
pub(in crate::spl) uninterp spec fn subsearch_columns(of: plain::Pipeline) -> Option<Seq<Text>>;

} // verus!
