//! At the end of an occurrence, the node finds nothing forbidden exactly where the meaning's missing
//! events rule nothing out.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Found, Search, SequenceOf, Shared};
use opentide_semantics::value::{Key as Joined, Value};
use vstd::prelude::*;

use super::keys::is_key_of;
use super::state::is_begun;
use super::{events_of, is_set};
use crate::eql::meaning::sequences::{is_ruled_out, positive};
use crate::eql::meaning::steps::Log;
use crate::told::pending::{Readings, none_there};

verus! {

/// What the two rule out of a whole occurrence.
pub proof fn lemma_ruled(
    log: Log,
    q: Sequence,
    s: SequenceOf,
    r: Readings,
    x: Search,
    rank: Seq<int>,
    key: Seq<Joined>,
    values: Seq<Value>,
    found: Found,
)
    requires
        is_set(log, q, s, r, x, rank),
        is_key_of(log, q, key, values),
        found.len() == positive(q).len(),
        is_begun(log, x, rank, Shared::Is(key), found, rank.len() as int),
    ensures
        none_there(x, r, found, x.slots.len()) <==> !is_ruled_out(
            log,
            q,
            values,
            events_of(log, found),
        ),
{
    admit();
}

} // verus!
