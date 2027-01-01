//! What the contract of `query::assemble` does not say: a wrong plan meets it. This is no fact of
//! the lowering, only of what was written of it.
//!
//! `assemble` says that there are a lowering and lines of which the plan is made. Most of what ties
//! the plan to them is asked only of a lowering whose set of the events that may be absent is in
//! order (`btree_set_inv`), which the contract does not say of the one that there is.

use std::collections::BTreeSet;

use super::Lowering;
use super::fits::{grows, has_counted, input_grows};
use super::given::{Side, Step};
use super::lines::{Columns, Steps, columns_of, steps_through};
use super::marked::{Writing, defined_by, steps_covered, writes_told};
use super::query::{
    Events, Outcomes, Read, defined_from, has_joins, is_made_of, is_read, read_by, sorted_from,
};
use super::sorting::{Sorting, just_those, lines_covered, reads_right, sorted_told, sorts};
use super::whole::{Made, Whole, is_beside, is_made, is_plan_of, is_whole, taken_by};
use crate::form::Predicate;
use opentide_core::ByteSpan;
use opentide_semantics::json as formal;
use opentide_semantics::value::Text;
use opentide_yaral::reading::{Part, Query};
use vstd::prelude::*;
use vstd::std_specs::btree::btree_set_inv;

verus! {

/// What `assemble` ensures of a plan that is no box.
pub(super) open spec fn meets(
    before: Lowering,
    end: Lowering,
    j: formal::Json,
    query: Query,
) -> bool {
    exists|of: Whole, made: Made| #[trigger]
        is_plan_of(of, made, j, query) && is_made_of(before, made, query) && of.then == end
            && exists|read: Read| #[trigger] has_joins(before, of, made, query, read)
}

/// A lowering grows whatever set of absent events both have.
proof fn lemma_grows_so(was: Lowering, is: Lowering, bad: BTreeSet<usize>)
    requires
        grows(was, is),
    ensures
        grows(Lowering { optional: bad, ..was }, Lowering { optional: bad, ..is }),
{
    let (a, b) = (Lowering { optional: bad, ..was }, Lowering { optional: bad, ..is });
    assert forall|name: Text| #[trigger] has_counted(a, name) implies has_counted(b, name) by {
        assert(has_counted(was, name));
        assert(has_counted(is, name));
    }
    assert forall|i: int| 0 <= i < a.inputs@.len() implies input_grows(
        a.inputs@[i],
        #[trigger] b.inputs@[i],
    ) by {
        assert(input_grows(was.inputs@[i], is.inputs@[i]));
    }
}

/// Of no steps nothing was written, whatever set a lowering has.
proof fn lemma_none_written<'a, 's>(
    from: Lowering<'a, 's>,
    m: Lowering<'a, 's>,
    mid: Lowering<'a, 's>,
    bad: BTreeSet<usize>,
    lines: Seq<&Part>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    none: Events,
    had: Events,
    by: Writing,
)
    requires
        defined_by(from, m, mid, lines, none, had, sides, steps, by),
        steps.len() == 0,
    ensures
        ({
            let (a, b) = (Lowering { optional: bad, ..m }, Lowering { optional: bad, ..mid });
            steps_covered(a, lines, sides, steps) ==> writes_told(
                a,
                b,
                lines,
                sides,
                steps,
                none,
                had,
                by,
            )
        }),
{
    let (a, b) = (Lowering { optional: bad, ..m }, Lowering { optional: bad, ..mid });
    if steps_covered(a, lines, sides, steps) {
        assert(steps_covered(m, lines, sides, steps));
        lemma_grows_so(m, mid, bad);
        assert forall|i: int| 0 <= i < by.bound.len() implies (#[trigger] by.bound[i]).len()
            == 0 by {
            assert(just_those(by.bound[i], 0, super::marked::column_on(steps, i)));
            if by.bound[i].len() > 0 {
                let x = by.bound[i][0];
            }
        }
        assert forall|i: int| 0 <= i < by.filters.len() implies (#[trigger] by.filters[i]).len()
            == 0 by {
            assert(just_those(by.filters[i], 0, super::marked::test_on(steps, i)));
            if by.filters[i].len() > 0 {
                let x = by.filters[i][0];
            }
        }
    }
}

/// Of no lines nothing was sorted.
proof fn lemma_none_sorted<'a, 's>(
    mid: Lowering<'a, 's>,
    then: Lowering<'a, 's>,
    bad: BTreeSet<usize>,
    lines: Seq<&Part>,
    used: Seq<bool>,
    had: Events,
    r: Events,
    by: Sorting,
)
    requires
        lines.len() == 0,
        sorts(lines, used, 0, had, r, by),
        lines_covered(mid, lines, used) ==> sorted_told(mid, then, lines, had, r, by),
    ensures
        ({
            let (a, b) = (Lowering { optional: bad, ..mid }, Lowering { optional: bad, ..then });
            lines_covered(a, lines, used) ==> sorted_told(a, b, lines, had, r, by) && reads_right(
                a,
                lines,
                had,
                r,
                by,
            )
        }),
{
    let (a, b) = (Lowering { optional: bad, ..mid }, Lowering { optional: bad, ..then });
    if lines_covered(a, lines, used) {
        assert(lines_covered(mid, lines, used));
        lemma_grows_so(mid, then, bad);
        assert forall|k: int| 0 <= k < by.filters.len() implies (#[trigger] by.filters[k]).len()
            == 0 by {
            if by.filters[k].len() > 0 {
                let x = by.filters[k][0];
            }
        }
        if by.pairs.len() > 0 {
            let x = by.pairs[0];
        }
        assert(by.pairs.len() == 0);
    }
}

/// A plan over any rows at all (`wrong.from`) and with any filters for `condition` meets it, of a
/// query without `events` and `outcome`, `condition: $e`.
#[verifier::spinoff_prover]
proof fn lemma_meets_wrongly<'a, 's, 'p>(
    before: Lowering<'a, 's>,
    first: Lowering<'a, 's>,
    then: Lowering<'a, 's>,
    after: Lowering<'a, 's>,
    read: Read<'p>,
    query: Query,
    bad: BTreeSet<usize>,
    wrong: Whole<'a, 's>,
    outcomes: Outcomes,
    filters: Seq<(Predicate, ByteSpan)>,
    j: formal::Json,
)
    requires
        read_by(before, first, then, query, after, read),
        before.inputs@.len() == 0,
        query.events@.len() == 0,
        query.outcome@.len() == 0,
        !btree_set_inv(&bad),
        columns_of(outcomes) == (Columns { aggregates: seq![], after: seq![], rows: seq![] }),
        is_whole(
            wrong,
            j,
            taken_by(read.grouped, read.rest.keys@),
            read.rest.window,
            outcomes,
            filters,
        ),
        is_beside(wrong, read.rest.window, query),
    ensures
        meets(before, wrong.then, j, query),
{
    let then2 = Lowering { optional: bad, ..then };
    let after2 = Lowering { optional: bad, ..after };
    let (mid, lines, used, had) = choose|
        mid: Lowering,
        lines: Seq<&Part>,
        used: Seq<bool>,
        had: Events,
    | #[trigger]
        sorted_from(first, mid, then, query.events@, lines, used, had, read.events);
    let mid2 = Lowering { optional: bad, ..mid };
    assert(lines.len() == 0) by {
        assert(super::parts::pointed(lines).len() == 0);
    }
    let (from, none) = choose|from: Lowering, none: Events| #[trigger]
        defined_from(first, from, mid, lines, none, had);
    let (m, sides, steps, by) = choose|m: Lowering, sides: Seq<Side>, steps: Seq<Step>, by: Writing|
     #[trigger]
        defined_by(from, m, mid, lines, none, had, sides, steps, by);
    let m2 = Lowering { optional: bad, ..m };
    assert(sides.len() == 0) by {
        if sides.len() > 0 {
            assert(super::given::side_right(from, lines, sides[0]));
        }
    }
    assert(steps.len() == 0) by {
        if steps.len() > 0 {
            assert(super::given::step_right(sides, steps.take(0), steps[0]));
        }
    }
    lemma_none_written(from, m, mid, bad, lines, sides, steps, none, had, by);
    assert(defined_by(from, m2, mid2, lines, none, had, sides, steps, by));
    assert(defined_from(first, from, mid2, lines, none, had));
    let sorting = choose|by: Sorting| #[trigger]
        sorts(lines, used, lines.len() as int, had, read.events, by) && (
        super::sorting::lines_covered(mid, lines, used) ==> super::sorting::sorted_told(
            mid,
            then,
            lines,
            had,
            read.events,
            by,
        ) && super::sorting::reads_right(mid, lines, had, read.events, by));
    lemma_none_sorted(mid, then, bad, lines, used, had, read.events, sorting);
    assert(super::sorting::is_sorted(mid2, then2, lines, used, had, read.events));
    assert(sorted_from(first, mid2, then2, query.events@, lines, used, had, read.events));
    assert(super::query::are_sorted(first, then2, query.events@, read.events));
    assert(super::started::groups_first(then2, query, after2, read.names@, read.rest, read.grouped))
        by {
        use super::keyed::keys_covered;
        use super::clauses::timed_unsplit;
        assert(timed_unsplit(after2) == timed_unsplit(after)) by {
            if timed_unsplit(after2) {
                let i = choose|i: int| #[trigger] super::joins::events_at(after2, i);
                assert(super::joins::events_at(after, i));
                assert(super::clauses::no_stage(after)) by {
                    assert(after.inputs == after2.inputs);
                }
            }
            if timed_unsplit(after) {
                let i = choose|i: int| #[trigger] super::joins::events_at(after, i);
                assert(super::joins::events_at(after2, i));
                assert(super::clauses::no_stage(after2)) by {
                    assert(after.inputs == after2.inputs);
                }
            }
        }
        assert(keys_covered(then2, read.names@) ==> keys_covered(then, read.names@)) by {
            reveal(keys_covered);
        }
        if grows(then, Lowering { rows: then.rows, ..after }) {
            lemma_grows_so(then, Lowering { rows: then.rows, ..after }, bad);
        }
    }
    assert(read_by(before, first, then2, query, after2, read));
    assert(is_read(before, query, after2, read));
    let made = Made {
        first: after2,
        last: before,
        by: read.rest.keys@.len() > 0,
        grouped: read.grouped,
        keys: read.rest.keys@,
        window: read.rest.window,
        outcomes,
        filters,
    };
    let all = Steps { at: seq![after2], made: seq![columns_of(outcomes)], mid: seq![] };
    assert(steps_through(all, query.outcome@, made.by, made.grouped));
    assert(super::fits::proved_in(made.first) ==> is_made(made, all, query));
    assert(has_joins(before, wrong, made, query, read));
    assert(is_plan_of(wrong, made, j, query));
}

} // verus!
