//! What is said of a first stage that reads no event is said of some: a condition of `started`
//! that nothing meets fails this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Stage};
#[cfg(verus_keep_ghost)]
use super::started::{told_made, whole_second};
#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;
use vstd::prelude::*;

verus! {

/// `makeresults`, in a run that starts at a whole second.
proof fn check_makeresults_is_told(of: Stage, g: Ground)
    requires
        of.name@ == "makeresults"@,
        of.options@.len() == 0,
        of.does == Does::Makeresults(false),
        g.run.now == 1_700_000_000_000_000_000,
    ensures
        told_made(of),
        whole_second(g),
{
}

} // verus!
