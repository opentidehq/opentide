//! What the commands that compute over groups of rows give: `stats`, `chart`,
//! `eventstats`, `streamstats`, `top`, `rare`, `tstats` and `bin` (`bucket`,
//! `discretize`), and what each aggregate of `aggregates.toml` gives.
//!
//! Each command is a relation between the table before it and the table after it
//! ([`super::command`]). A form of a command that this file does not say is a box:
//! [`boxed`](super::boxed), and [`stops`] holds of it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched};
use vstd::prelude::*;

verus! {

// TEMP(spl): said by T5b
/// `stats`.
pub(in crate::spl) uninterp spec fn stats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `chart`.
pub(in crate::spl) uninterp spec fn chart_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `eventstats`.
pub(in crate::spl) uninterp spec fn eventstats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `streamstats`.
pub(in crate::spl) uninterp spec fn streamstats_command(
    s: Searched,
    of: plain::Stage,
    counts: plain::Counts,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `top`.
pub(in crate::spl) uninterp spec fn top_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `rare`.
pub(in crate::spl) uninterp spec fn rare_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `tstats`.
pub(in crate::spl) uninterp spec fn tstats_command(
    s: Searched,
    of: plain::Stage,
    tstats: plain::Tstats,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// `bin`, `bucket` and `discretize`.
pub(in crate::spl) uninterp spec fn bin_command(
    s: Searched,
    of: plain::Stage,
    words: Vec<plain::Word>,
    first: bool,
    before: Flow,
    after: Flow,
) -> bool;

// TEMP(spl): said by T5b
/// Whether Splunk may fail the search at one of these commands, where the table before
/// it is `before`: at a form that is a box, and where Splunk refuses it.
pub(in crate::spl) uninterp spec fn stops(
    s: Searched,
    of: plain::Stage,
    first: bool,
    before: Flow,
) -> bool;

} // verus!
