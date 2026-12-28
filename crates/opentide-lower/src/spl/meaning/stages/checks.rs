//! The meaning of the commands at measured cases of `tests/cases/spl.json` and of
//! Splunk Enterprise 10.6.1, each named by its search. A lemma says what is allowed
//! there and that a wrong answer is not, so a meaning that allows everything fails here.
//! The cases of each file of commands are in a file of their own: [`rows`],
//! [`statistics`] and [`joined`]. This one holds the frame: how stages follow one
//! another, and which stages are boxes.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::super::super::plain;
#[cfg(verus_keep_ghost)]
use super::{Flow, Searched, chained, command, is_box, nothing, pipeline, run, through};
use vstd::prelude::*;

pub mod joined;
pub mod rows;
pub mod statistics;

verus! {

/// A pipeline of one stage gives what that stage gives at the start: before it there is
/// no row, and it is the first.
pub(in crate::spl) proof fn check_one_stage(s: Searched, of: plain::Pipeline, after: Flow)
    requires
        of.stages@.len() == 1,
    ensures
        pipeline(s, of, after) <==> command(s, of.stages@[0], true, nothing(), after),
{
    if pipeline(s, of, after) {
        let flows = choose|flows: Seq<Flow>| #[trigger]
            through(flows, 1) && chained(s, of, flows) && flows.last() == after;
        assert(command(s, of.stages@[0], true, flows[0], flows[1]));
    }
    if command(s, of.stages@[0], true, nothing(), after) {
        let flows = seq![nothing(), after];
        assert(through(flows, 1) && chained(s, of, flows) && flows.last() == after);
    }
}

/// No more stages than a pipeline has: tables through more give nothing.
pub(in crate::spl) proof fn check_past_the_end(
    s: Searched,
    of: plain::Pipeline,
    n: nat,
    after: Flow,
)
    requires
        n > of.stages@.len(),
    ensures
        !run(s, of, n, after),
{
}

/// `timechart` is a box: nothing but its name is read, and no file here says it.
pub(in crate::spl) proof fn check_timechart_is_a_box(of: plain::Stage)
    requires
        of.name@ == "timechart"@,
        of.does is Unread,
    ensures
        is_box(of),
{
}

/// `reverse` and `noop` are said, though nothing but their names is read.
pub(in crate::spl) proof fn check_reverse_and_noop_are_said(of: plain::Stage)
    requires
        of.name@ == "reverse"@ || of.name@ == "noop"@,
        of.does is Unread,
    ensures
        !is_box(of),
{
}

/// `stats` and `eventstats` are said; `sistats` is a box.
pub(in crate::spl) proof fn check_statistics_said(of: plain::Stage)
    requires
        of.does is Counts,
    ensures
        of.name@ == "stats"@ ==> !is_box(of),
        of.name@ == "eventstats"@ ==> !is_box(of),
        of.name@ == "sistats"@ ==> is_box(of),
{
}

/// A search, an `eval` and a `join` are never boxes by their kind: their files say
/// which of their forms are.
pub(in crate::spl) proof fn check_never_boxed_by_kind(of: plain::Stage)
    requires
        of.does is Search || of.does is Eval || of.does is Join,
    ensures
        !is_box(of),
{
}

} // verus!
