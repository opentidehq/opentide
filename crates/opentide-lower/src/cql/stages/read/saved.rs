//! A call of a saved search as a stage, from LogScale's page on saved searches
//! (<https://library.humio.com/crowdstrike-query-language/syntax-function-user.html>)
//! and on user parameters
//! (<https://library.humio.com/crowdstrike-query-language/syntax-fields-user-input.html>).
//!
//! A saved search "can be used as a function as part of other queries": its stages
//! stand where it is called. "The saved query can be called with the supplied
//! arguments value for each named parameter", and "the parameter and value provided to
//! saved queries in this way are limited to string values"; one not given takes its
//! default (`?{argument=default}`), and one with neither stands for `*` (the case "a
//! parameter with neither is a star").
//!
//! Which search a name stands for is the context's: "resolution of the names for a
//! saved search is subject to the resource referencing rules". The meaning names it,
//! [`saved_search`], and does not compute it.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{DEPTH, Layout, room};
#[cfg(verus_keep_ghost)]
use super::branches::pipeline_reads;

verus! {

/// The saved search that the call at `at` of a query's text names, in the context the
/// query runs in: its text, and its stages as that text is read, where each `?name`
/// stands for the text of the argument of that name, or else for its declared default,
/// or else for `*`, each as a string (a `*` in it still a pattern: the case "an
/// unquoted argument keeps its backslashes and its star"). None where the context has
/// no search of that name, or one that an argument names no parameter of, or one that
/// does not parse.
pub uninterp spec fn saved_search(query: Text, at: ByteSpan) -> Option<(Text, Pipeline)>;

/// `$name(…)`, where the call starts at `at`: the stages of the saved search, one
/// after another, over all the events (the case "a stage after a saved search reads
/// its rows"), read one level deeper than the call.
pub open spec fn saved_means(
    query: Text,
    before: Layout,
    at: ByteSpan,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool
    decreases room(depth), 2nat, 0nat, 0nat,
{
    depth < DEPTH && match saved_search(query, at) {
        Some((text, body)) => pipeline_reads(text, depth, before, body, stage),
        None => false,
    }
}

} // verus!
