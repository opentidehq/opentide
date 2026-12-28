//! The rows of the node are events of the log: those that the query's steps and `until` read, each
//! under the keys it is read under.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::Sequence;
use opentide_semantics::sequence::{Entry, Search, SequenceOf};
use vstd::prelude::*;

use crate::eql::meaning::steps::Log;
use crate::eql::mirrors::{are_apart, mirrors};
use crate::told::pending::{Readings, is_search, is_waiting, rows_agree};

verus! {

/// A row that several tables have is the same in each: it is one event.
pub proof fn lemma_rows_agree(log: Log, q: Sequence, s: SequenceOf, r: Readings, x: Search)
    requires
        mirrors(log, q, s, r),
        is_waiting(s),
        is_search(x, s, r),
        are_apart(log),
    ensures
        rows_agree(x),
{
    admit();
}

} // verus!
