//! The arguments of the stages that write several fields of each event.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::boxes::unnumbered;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{Stage, each_by};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, texts};
#[cfg(verus_keep_ghost)]
use super::super::{Event, rows};
#[cfg(verus_keep_ghost)]
use super::columns::{in_the_run, names_given, of_parameters, rows_asked, spelled};

verus! {

// ---- lowercase()
/// The fields whose values `lowercase()` puts in lower case: "Lower-cases the contents
/// ... of a string field" (functions-lowercase). `field`, which may stand without its
/// name, is required; `include` is `values` unless it says field names, which is left
/// to a box, as `locale` is.
pub open spec fn lowercase_names(call: Call) -> Option<Seq<Text>> {
    let args = args_of(call);
    let values = match argument(args, "include"@) {
        Some(arg) => spelled(arg) == Some("values"@),
        None => true,
    };
    match names_given(args, "field"@) {
        Some(named) => if !call.stray && of_parameters(args, seq!["field"@, "include"@]) && values
            && named.len() > 0 {
            Some(named)
        } else {
            None
        },
        None => None,
    }
}

/// `lower()` of each of those fields, in place.
pub open spec fn lowercased(named: Seq<Text>) -> spec_fn(Ground, Event) -> Event {
    |g: Ground, x: Event|
        rows::lowercase(
            rows_asked(g),
            x,
            named,
            |v: Value| texts::cased_of(in_the_run(g), false, v),
        )
}

/// What `lowercase()` means.
pub open spec fn lowercase_means(
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    stage: Stage,
    after: Layout,
) -> bool {
    lowercase_names(call) matches Some(named) && stage == each_by(
        super::super::super::flow::fills::made_by(lowercased(named)),
    ) && after == sets_in(before, unnumbered(named))
}

} // verus!
