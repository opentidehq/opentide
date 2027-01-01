//! That no line of `events` is left out of the joins: which line each thing that they ask is of,
//! from what `Lowering::events` made of the lines.
//!
//! What is proved ([`lemma_has_lines`]): where each line of a query assigns a placeholder from one
//! field or is a test (`stood::plain_lines`, `stood::one_each`), each test is a filter, a key or a
//! condition, and each line that assigns a placeholder gives it to an input of the joins, or is a
//! filter of one that has it by another line. What gives an input a placeholder is a line that
//! assigns that one, and a filter of such a line stands on an input that has it
//! ([`lemma_given_lines`]). That is the part `stood::has_lines` of the premise `stood::handed`, but
//! for the zero values, from `query::are_sorted` and where the joins have what the lowering wrote
//! ([`gives_of`], `stood::lines_of`). A line of placeholders alone is a filter of an input that is
//! there, as each placeholder has one ([`lemma_lands_all`], `sorting::lands`).
//!
//! Left out: the other part, `stood::says_lines`, that what the joins read of a row is what
//! those lines say of the events; and that there is a filter for each zero value asked for.
//!
//! Ghost only.

use opentide_semantics::value::Text;
use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;

use super::Lowering;
use super::fed::Fed;
use super::fits::input_of;
use super::given::{
    Side, Step, gives_field, is_held, lemma_giver, says_side, side_right, step_right,
};
use super::linked::{Chained, given_to};
use super::marked::{
    Writing, condition_of, defined_by, given_up_to, gives_to, has_mark, lemma_line_marked,
    steps_covered, test_on,
};
use super::meaning::stages::events::Ctx;
use super::meaning::stages::reads::sides as sides_of;
use super::query::Events;
use super::sorting::{Place, Sorting, just_those, lands, lands_all, reads_right, sorts};
use super::stood::{
    Lines, Sifts, asks_zero, assigns, defined, defines, gives_at, has_lines, is_joined, is_line,
    is_test, lemma_sorted_lines, line_at, lines_of, one_each, plain_lines, sifted_by, sorts_query,
};

verus! {

/// Which line gave each placeholder to each input, and which line each filter that
/// `Lowering::definitions` wrote is of: `at` is the place in the query of each line.
pub(super) open spec fn gives_of(
    of: Lines,
    l: Lowering,
    chain: Chained,
    feds: Seq<Fed>,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    at: Seq<int>,
) -> bool {
    &&& forall|n: int, a: int|
        0 <= n < l.placeholders.entries().len() && 0 <= a < chain.len() && #[trigger] given_to(
            l,
            chain,
            n,
            a,
        ) ==> (of.gives)(n, a) == at[l.placeholders.entries()[n].1.by@[chain[a].0] as int]
    &&& forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < by.filters[chain[a].0 as int].len() ==> g
            < feds[a].tests.len() && #[trigger] (of.filters)(a, g) == Sifts::Again(
            at[condition_of(sides, steps, by.filters[chain[a].0 as int][g]) as int],
        )
}

/// A plain line that is an equality with a variable for a side assigns just that variable.
proof fn lemma_side_defines(query: Query, i: int, name: Text, other: Part)
    requires
        plain_lines(query),
        is_line(query, i),
        says_side(line_at(query, i), name, other),
    ensures
        defines(query, i, name),
{
    let part = line_at(query, i);
    if defined(part) is None {
        assert(is_test(query, i));
        assert(sides_of(part).len() > 0);
    }
}

/// Whether what the joins have of a placeholder is of the lines that assign it: an input has it by
/// one of them, a filter of such a line stands on an input that has it, and none of them is left
/// out.
pub(super) open spec fn given_lines(
    l: Lowering,
    query: Query,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
    by: Writing,
) -> bool {
    let names = l.placeholders.entries();
    &&& forall|n: int, m: int|
        0 <= n < names.len() && 0 <= m < names.len() && (#[trigger] names[n]).0@ == (
        #[trigger] names[m]).0@ ==> n == m
    &&& forall|n: int, a: int|
        0 <= n < names.len() && 0 <= a < chain.len() && #[trigger] given_to(l, chain, n, a)
            ==> defines(query, (of.gives)(n, a), names[n].0@)
    &&& forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < by.filters[chain[a].0 as int].len() ==> again_of(
            l,
            query,
            chain,
            a,
            #[trigger] (of.filters)(a, g),
        )
    &&& forall|i: int, y: Text| #[trigger]
        defines(query, i, y) ==> exists|n: int, a: int| #[trigger]
            gives_at(l, chain, feds, of, i, y, n, a)
}

/// Whether a filter is of a line that assigns a placeholder which the input has.
pub(super) open spec fn again_of(
    l: Lowering,
    query: Query,
    chain: Chained,
    a: int,
    what: Sifts,
) -> bool {
    what matches Sifts::Again(i) && exists|n: int|
        0 <= n < l.placeholders.entries().len() && #[trigger] given_to(l, chain, n, a) && defines(
            query,
            i,
            l.placeholders.entries()[n].0@,
        )
}

/// The lines that assign placeholders are what the joins have of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_given_lines(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    l: Lowering,
    query: Query,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        had.filters@.len() == was.inputs@.len(),
        sorts_query(query, lines, at, used),
        plain_lines(query),
        one_each(was, query),
        l.placeholders == mid.placeholders,
        forall|k: usize| k < was.inputs@.len() ==> #[trigger] is_joined(chain, k),
        forall|a: int| 0 <= a < chain.len() ==> (#[trigger] chain[a]).0 < was.inputs@.len(),
        gives_of(of, l, chain, feds, sides, steps, by, at),
    ensures
        given_lines(l, query, chain, feds, of, by),
{
    let names = l.placeholders.entries();
    let len = steps.len() as int;
    assert forall|n: int, a: int|
        0 <= n < names.len() && 0 <= a < chain.len() && #[trigger] given_to(
            l,
            chain,
            n,
            a,
        ) implies defines(query, (of.gives)(n, a), names[n].0@) by {
        let input = chain[a].0;
        assert(names[n].1.by@.contains_key(input));
        assert(given_up_to(sides, steps, len, names[n].0@, input, names[n].1.by@[input]));
        let k = choose|k: int|
            k < len && #[trigger] gives_to(sides, steps, k, names[n].0@, input) && condition_of(
                sides,
                steps,
                k,
            ) == names[n].1.by@[input];
        let side = sides[steps[k].side as int];
        assert(side_right(was, lines, side));
        assert(is_line(query, at[side.condition as int]));
        lemma_side_defines(query, at[side.condition as int], side.name@, *side.other);
    }
    assert forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < by.filters[chain[a].0 as int].len() implies again_of(
        l,
        query,
        chain,
        a,
        #[trigger] (of.filters)(a, g),
    ) by {
        let input = chain[a].0;
        let k = by.filters[input as int][g];
        assert(just_those(by.filters[input as int], len, test_on(steps, input as int)));
        assert(test_on(steps, input as int)(k));
        assert(step_right(sides, steps.take(k), steps[k]));
        let side = sides[steps[k].side as int];
        assert(side_right(was, lines, side));
        let i = at[side.condition as int];
        assert(is_line(query, i));
        lemma_side_defines(query, i, side.name@, *side.other);
        // The step before it that gives the placeholder.
        assert(is_held(sides, steps, side.name@, input));
        let j = lemma_giver(sides, steps, side.name@, input);
        assert(step_right(sides, steps.take(j), steps[j]));
        assert(gives_to(sides, steps, j, side.name@, input));
        assert(has_mark(names, side.name@, input));
        let n = choose|n: int|
            0 <= n < names.len() && (#[trigger] names[n]).0@ == side.name@
                && names[n].1.by@.contains_key(input);
        assert(given_to(l, chain, n, a));
    }
    assert forall|i: int, y: Text| #[trigger] defines(query, i, y) implies exists|n: int, a: int|
     #[trigger]
        gives_at(l, chain, feds, of, i, y, n, a) by {
        assert(is_line(query, i));
        let c = choose|c: int| 0 <= c < at.len() && at[c] == i;
        assert(line_at(query, at[c]) == *lines[c]);
        let path = defined(*lines[c])->Some_0.1;
        let input = input_of(was, path.of@)->Some_0 as usize;
        if let Kind::Compare(a, _, b, _) = lines[c].is {
            let other = if a.is is Variable {
                *b
            } else {
                *a
            };
            assert(says_side(*lines[c], y, other));
        }
        assert(gives_field(was, *lines[c], y, input));
        super::fits::lemma_input_named(was, path.of@);
        let n = lemma_line_marked(
            was,
            mid,
            is,
            lines,
            had,
            now,
            sides,
            steps,
            by,
            c as usize,
            y,
            input,
        );
        assert(is_joined(chain, input));
        let a = choose|a: int| 0 <= a < chain.len() && (#[trigger] chain[a]).0 == input;
        assert(given_to(l, chain, n, a));
        if names[n].1.by@[input] != c {
            let g = choose|g: int|
                0 <= g < by.filters[input as int].len() && condition_of(
                    sides,
                    steps,
                    #[trigger] by.filters[input as int][g],
                ) == c;
            assert((of.filters)(a, g) == Sifts::Again(i));
        }
        assert(gives_at(l, chain, feds, of, i, y, n, a));
    }
}

/// What `definitions` leaves has an input for each filter: each placeholder is of some input, so a
/// line of placeholders alone is said of one that is there.
pub(super) proof fn lemma_lands_all(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        steps_covered(mid, lines, sides, steps),
        was.placeholders.entries().len() == 0,
        was.inputs@.len() > 0,
    ensures
        lands_all(is),
{
    assert(is.placeholders == mid.placeholders);
    assert(is.inputs@.len() == was.inputs@.len());
    assert(is.inputs.len() == is.inputs@.len());
}

/// No line is left out of the joins: `stood::has_lines`, where each zero value that `match` asks for
/// is a filter.
pub(super) proof fn lemma_has_lines(
    from: Lowering,
    l: Lowering,
    ctx: Ctx,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    sorting: Sorting,
    by: Writing,
    chain: Chained,
    feds: Seq<Fed>,
    of: Lines,
)
    requires
        sorts_query(ctx.query, lines, at, used),
        sorts(lines, used, lines.len() as int, had, now, sorting),
        reads_right(from, lines, had, now, sorting),
        lands_all(from),
        had.filters@.len() == from.inputs@.len(),
        forall|k: usize| k < had.filters@.len() ==> #[trigger] is_joined(chain, k),
        feds.len() == chain.len(),
        lines_of(of, sorting, at, chain, feds, had, now),
        given_lines(l, ctx.query, chain, feds, of, by),
        forall|y: Text| #[trigger]
            asks_zero(ctx, y) && assigns(ctx.query, y) ==> sifted_by(feds, of, Sifts::Zero(y)),
    ensures
        has_lines(l, now, ctx, chain, feds, of),
{
    assert forall|n: int| 0 <= n < lines.len() implies (
    #[trigger] sorting.places[n] matches Place::Below(on) ==> on.len() > 0 && on[0]
        < had.filters@.len()) by {
        if let Place::Below(on) = sorting.places[n] {
            assert(lands(from, on));
        }
    }
    assert forall|i: int| #[trigger] is_test(ctx.query, i) implies {
        ||| sifted_by(feds, of, Sifts::Line(i))
        ||| exists|m: int| 0 <= m < now.pairs@.len() && #[trigger] (of.pairs)(m) == i
        ||| exists|k: int, g: int|
            0 < k < chain.len() && 0 <= g < chain[k].1@.len() && #[trigger] (of.wheres)(k, g) == i
    } by {
        lemma_sorted_lines(ctx, lines, at, used, had, now, sorting, chain, feds, of, i);
    }
}

} // verus!
