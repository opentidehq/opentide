//! The contract between the parts of SPL's proof: when a row of the module is the
//! row that a condition or a value is asked of.
//!
//! The proof of a condition starts from [`fits`] and gives `told::true_when` with
//! [`holds`](super::meaning::terms::holds) or [`truth`](super::meaning::values::truth);
//! that of a value gives `told::worth` with [`value`](super::meaning::values::value).
//! The proof of a stage has to show that the rows it gives are laid out as the
//! columns it leaves say. None unfolds the meaning of another.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, listed};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning::{Layout, On, can_hold, column_of, is_arrival, is_time, may_have, read};
#[cfg(verus_keep_ghost)]
use super::table::{Column, Kind};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

verus! {

/// Some runs of a search.
pub type Runs = spec_fn(Ground) -> bool;

/// What does not change in a whole search: the user's time zone, where it is known,
/// and the text that was read.
pub ghost struct Whole {
    /// The time zone.
    pub zone: Option<Text>,
    /// The search with its macros expanded.
    pub read: Text,
    /// The runs of which something is said, beside what each run of Splunk's has
    /// (`flows::as_splunk`): those within what the stages of the search are proved for
    /// ([`whole`](super::whole)).
    pub runs: Runs,
}

/// What is asked of a row that no list function looks into.
pub open spec fn asked_of(w: World, of: Whole, cols: Layout, row: Record) -> On {
    On {
        env: w.env,
        own: w.module.tokenizers,
        now: w.run.now,
        zone: of.zone,
        read: of.read,
        row,
        cols,
        held: Map::empty(),
    }
}

/// Whether nothing in a list is a list, a map or missing. Splunk's fields hold texts
/// and lists of them: "Fields are texts" (profile, "fields").
pub open spec fn is_flat(v: Value) -> bool {
    forall|i: int|
        0 <= i < listed(v).len() ==> {
            let x = #[trigger] listed(v)[i];
            !(x is List) && !(x is Map) && (x is Missing ==> v is Missing)
        }
}

/// Whether a row has what the layout says of its columns.
pub open spec fn laid_out(on: On) -> bool {
    &&& forall|at: Text| is_flat(#[trigger] read(on, at))
    &&& forall|name: Text| #[trigger]
        on.cols.known.contains_key(name) ==> can_hold(
            on.cols.known[name],
            read(on, column_of(name)),
        )
    &&& forall|name: Text|
        !#[trigger] may_have(on.cols, name) ==> read(
            on,
            column_of(name),
        ) is Missing
        // A column that nobody knows holds no time.
    &&& forall|name: Text|
        !on.cols.known.contains_key(name) ==> can_hold(
            Column { kind: Kind::Text, list: true, evaluated: false },
            #[trigger] read(on, column_of(name)),
        )
    &&& on.cols.clock is Own ==> is_time(read(on, "$time"@))
    &&& is_arrival(on.cols, "_indextime"@) ==> is_time(read(on, "$arrived"@)) || read(
        on,
        "$arrived"@,
    ) is Missing
}

/// Whether a place of the module sees what `on` is asked of: the same answers, run
/// and row, the elements that are looked at under their names, and columns that hold
/// what the layout says.
pub open spec fn fits(on: On, w: World, at: Scope) -> bool {
    &&& admits(w.module, w.env)
    &&& on.env == w.env
    &&& on.own == w.module.tokenizers
    &&& on.now == w.run.now
    &&& on.row == at.row
    &&& forall|name: Text| #[trigger]
        on.cols.elements.contains_key(name) ==> {
            let element = on.cols.elements[name];
            &&& on.held.contains_key(element)
            &&& at.elements.contains_key(element)
            &&& at.elements[element] == on.held[element]
            &&& !(on.held[element] is List)
            &&& !(on.held[element] is Map)
            &&& !(on.held[element] is Time)
        }
    &&& laid_out(on)
}

/// A row that no list function looks into fits where its place has the row, and the
/// columns hold what the layout says.
pub proof fn lemma_a_row_fits(w: World, of: Whole, cols: Layout, at: Scope)
    requires
        admits(w.module, w.env),
        cols.elements == Map::<Text, Text>::empty(),
        laid_out(asked_of(w, of, cols, at.row)),
    ensures
        fits(asked_of(w, of, cols, at.row), w, at),
{
}

} // verus!
