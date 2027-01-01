//! What is said of a first stage that reads no event is said of some: a condition of `started`
//! or of `filed` that nothing meets fails this.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::filed::{file_in_reach, told_file};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::Searched;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::is_file;
#[cfg(verus_keep_ghost)]
use super::plain::{Does, Inputlookup, Stage};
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

/// `inputlookup f.csv`, in a run whose file has no row.
proof fn check_inputlookup_is_told(of: Stage, asks: Inputlookup, s: Searched)
    requires
        of.options@.len() == 0,
        asks.terms is None,
        asks.name@ == "f.csv"@,
        (s.env.references)(asks.name@).len() == 0,
    ensures
        told_file(of, asks),
        file_in_reach(s, asks),
{
    reveal_strlit("f.csv");
    reveal_strlit(".csv");
    assert(asks.name@.subrange(1, 5) =~= ".csv"@);
    assert(is_file(asks.name@));
}

} // verus!
