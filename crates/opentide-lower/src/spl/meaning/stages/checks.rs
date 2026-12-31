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
use super::{
    Flow, Searched, a_stage, a_table, asks_order, chained, command, in_some_order, is_box,
    joined as joins, lemma_as_it_is, loose, nothing, pipeline, run, step, streamed, streams_on,
    through,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
use vstd::prelude::*;

pub mod joined;
pub mod rows;
pub mod statistics;

verus! {

/// What the first stage of a pipeline gives is what its command gives at the start.
proof fn lemma_first_step(s: Searched, of: plain::Pipeline, before: Flow, after: Flow)
    requires
        of.stages@.len() == 1,
    ensures
        step(s, of, 0, before, after) == command(s, of.stages@[0], true, before, after),
{
    assert(!streamed(of, 0) && !loose(of, 0));
}

/// One stage may give a table where its command does, and only there.
#[verifier::spinoff_prover]
proof fn lemma_first_run(s: Searched, of: plain::Pipeline, after: Flow)
    requires
        of.stages@.len() == 1,
    ensures
        run(s, of, 1, after) == command(s, of.stages@[0], true, nothing(), after),
{
    hide(is_box);
    lemma_first_step(s, of, nothing(), after);
    assert(a_stage(of.stages@[0]));
    if run(s, of, 1, after) {
        let flows = choose|flows: Seq<Flow>| #[trigger]
            through(flows, 1) && chained(s, of, flows) && flows.last() == after;
        assert(step(s, of, 0, flows[0], flows[1]));
    }
    if command(s, of.stages@[0], true, nothing(), after) {
        let flows = seq![nothing(), after];
        assert(through(flows, 1) && chained(s, of, flows) && flows.last() == after);
    }
}

/// A pipeline of one stage gives what that stage gives at the start, before which there is
/// no row; in any order where it gives events.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_one_stage(s: Searched, of: plain::Pipeline, after: Flow)
    requires
        of.stages@.len() == 1,
    ensures
        command(s, of.stages@[0], true, nothing(), after) ==> pipeline(s, of, after),
        !(of.stages@[0].does is Search || of.stages@[0].does is Multisearch) ==> (pipeline(
            s,
            of,
            after,
        ) <==> command(s, of.stages@[0], true, nothing(), after)),
        pipeline(s, of, after) ==> exists|given: Flow| #[trigger]
            a_table(given) && in_some_order(given, after) && command(
                s,
                of.stages@[0],
                true,
                nothing(),
                given,
            ),
{
    hide(is_box);
    hide(in_some_order);
    lemma_as_it_is(after);
    lemma_first_run(s, of, after);
    assert(a_table(after));
    if pipeline(s, of, after) && loose(of, 1) {
        let given = choose|given: Flow| #[trigger]
            a_table(given) && in_some_order(given, after) && run(s, of, 1, given);
        lemma_first_run(s, of, given);
        assert(a_table(given));
    }
}

/// `index=main | head 3`: `head` reads the events newest first, and no other order of them
/// is allowed; `index=main | eval x=1 | head 3` too.
pub(in crate::spl) proof fn check_head_reads_newest(
    s: Searched,
    of: plain::Pipeline,
    before: Flow,
    after: Flow,
)
    requires
        of.stages@.len() == 3,
        of.stages@[0].does is Search,
        of.stages@[1].does is Eval,
        of.stages@[2].does is Head,
    ensures
        step(s, of, 1, before, after) <==> command(s, of.stages@[1], false, before, after),
        step(s, of, 2, before, after) <==> command(s, of.stages@[2], false, before, after),
        !loose(of, 3),
{
    assert(streams_on(of.stages@[1]));
    assert(!streams_on(of.stages@[2]));
}

/// `index=main | stats list(id)` gives 6, 5, 4, 3, 2, 1, 7: `stats` may be given the events
/// in another order than newest first; so may `table`. After `eventstats`, which is given
/// them newest first, `stats` may too; after `head` it may not.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn check_stats_reads_any(
    s: Searched,
    of: plain::Pipeline,
    stats: plain::Pipeline,
    before: Flow,
    read: Flow,
    after: Flow,
)
    requires
        of.stages@.len() == 3,
        stats.stages@.len() == 2,
        of.stages@[0].does is Search && stats.stages@[0].does is Search,
        stats.stages@[1].does is Counts && stats.stages@[1].name@ == "stats"@,
        of.stages@[2] == stats.stages@[1],
        in_some_order(before, read),
        command(s, stats.stages@[1], false, read, after),
    ensures
        step(s, stats, 1, before, after),
        of.stages@[1].does is Counts && of.stages@[1].name@ == "eventstats"@ ==> step(
            s,
            of,
            2,
            before,
            after,
        ) && (step(s, of, 1, before, after) <==> command(s, of.stages@[1], false, before, after)),
        of.stages@[1].does is Head ==> (step(s, of, 2, before, after) <==> command(
            s,
            of.stages@[2],
            false,
            before,
            after,
        )),
{
    reveal_strlit("stats");
    reveal_strlit("eventstats");
    reveal_strlit("streamstats");
    assert("stats"@.len() == 5 && "eventstats"@.len() == 10 && "streamstats"@.len() == 11);
    assert(a_table(read));
    assert(!streams_on(of.stages@[2]));
    assert(!asks_order(of.stages@[2]));
    assert(streamed(stats, 1) && streamed(of, 1));
    assert(loose(stats, 1) && !asks_order(stats.stages@[1]) && !streams_on(stats.stages@[1]));
    assert(step(s, stats, 1, before, after));
    if of.stages@[1].does is Counts || of.stages@[1].does is Head {
        assert(!streams_on(of.stages@[1]));
        assert(!streamed(of, 2));
    }
}

/// `h=a | append [search h!=a] | head 3` over events of times 1 and 3, and of time 2: the
/// rows run newest first through both, so the later search's row is not last.
pub(in crate::spl) proof fn check_append_newest(
    sub: Flow,
    before: Flow,
    after: Flow,
    a: Record,
    b: Record,
    c: Record,
)
    requires
        after.cols.clock is Own,
        after.rows == seq![a, b, c],
        super::rows::instant_of(b) < super::rows::instant_of(c),
    ensures
        !joins::append_streams(true, sub, before, after),
{
    assert(after.rows[1] == b && after.rows[2] == c);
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
