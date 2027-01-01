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
//! And of the other part, `stood::says_lines`, what it says of the placeholders: the value that a
//! line gives one from a field is that of the event of its variable, whatever the others are
//! ([`lemma_given_own`]), so what an input holds on the row of its own event is what the line says
//! of the whole choice ([`lemma_held_own`]), where its columns hold what those lines give of one
//! event ([`columns_own`]).
//!
//! The columns which `definitions` wrote are of such lines, those that gave the input the
//! placeholders ([`lemma_columns_own`]), and of no other placeholder ([`lemma_put_placed`]); and no
//! line gives a placeholder to two inputs ([`lemma_given_apart`]).
//!
//! Left out here: that the term of each such column is worth on the row what its line gives of the
//! event (`read_rows::bound_told`), and that a filter is worth what its line says, which
//! `yaral::ordinary` proves where each line assigns a placeholder from a field or compares one field
//! with a literal; a key and a condition; and that there is a filter for each zero value asked for.
//!
//! Ghost only.

use opentide_semantics::env::Tuple;
use opentide_semantics::value::{Record, Text, Value, one, place, value_at};
use opentide_yaral::reading::{Kind, Part, Query};
use vstd::prelude::*;

use super::Lowering;
use super::fed::Fed;
use super::fits::input_of;
use super::given::{
    Side, Step, gives_field, is_held, lemma_giver, reads_input, says_side, side_right, some_reads,
    step_right,
};
use super::joint::of_placeholder;
use super::linked::{Chained, given_apart, given_to, held_of, input_at, mark, placed};
use super::joins::kept_well;
use super::marked::{
    Writing, column_on, condition_of, defined_by, given_up_to, gives_to, had_by, has_mark,
    lemma_line_marked, steps_covered, test_on,
};
use super::meaning::fields::seen;
use super::meaning::stages::events::{Bound, Ctx, Picks, events_of};
use super::meaning::stages::reads::{sides as sides_of, variables};
use super::parts::preorder;
use super::query::Events;
use super::read_rows::row_is;
use super::sifted::pairs_with;
use super::sorting::{Place, Sorting, just_those, lands, lands_all, reads_right, sorts};
use super::named::lemma_at_there;
use super::stood::{
    Lines, Sifts, asks_zero, assigns, bare_ask, defined, defines, given_by, gives_at, has_lines,
    is_joined, is_line, is_test, lemma_sorted_lines, line_at, lines_of, one_each, plain_lines,
    sifted_by, sorts_query,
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
pub(super) proof fn lemma_side_defines(query: Query, i: int, name: Text, other: Part)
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

/// The line by which an input has a placeholder assigns it from a field of that input.
#[verifier::spinoff_prover]
proof fn lemma_giver_input(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    query: Query,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    n: int,
    input: usize,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        sorts_query(query, lines, at, used),
        plain_lines(query),
        one_each(was, query),
        0 <= n < mid.placeholders.entries().len(),
        mid.placeholders.entries()[n].1.by@.contains_key(input),
    ensures
        ({
            let c = mid.placeholders.entries()[n].1.by@[input] as int;
            defined(*lines[c]) matches Some(d) && input_of(was, d.1.of@) == Some(input as int)
        }),
        assigns(query, mid.placeholders.entries()[n].0@),
{
    let names = mid.placeholders.entries();
    let len = steps.len() as int;
    let c = names[n].1.by@[input];
    assert(given_up_to(sides, steps, len, names[n].0@, input, c));
    let k = choose|k: int|
        k < len && #[trigger] gives_to(sides, steps, k, names[n].0@, input) && condition_of(
            sides,
            steps,
            k,
        ) == c;
    assert(step_right(sides, steps.take(k), steps[k]));
    let side = sides[steps[k].side as int];
    assert(side_right(was, lines, side));
    let i = at[c as int];
    assert(is_line(query, i) && line_at(query, i) == *lines[c as int]);
    lemma_side_defines(query, i, side.name@, *side.other);
    let path = defined(line_at(query, i))->Some_0.1;
    assert(defines(query, i, side.name@));
    let of = input_of(was, path.of@)->Some_0;
    // What the side reads is that field.
    let other = *side.other;
    assert(other.is == Kind::Field(path));
    assert(preorder(other)[0] == other);
    assert(reads_input(was, preorder(other)[0], of as usize));
    assert(some_reads(was, preorder(other), of as usize));
    assert(side.fields@.contains(of as usize));
}

/// Each placeholder is one that a line of `events` assigns.
pub(super) proof fn lemma_all_assigned(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    query: Query,
    lines: Seq<&Part>,
    at: Seq<int>,
    used: Seq<bool>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    name: Text,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        sorts_query(query, lines, at, used),
        plain_lines(query),
        one_each(was, query),
        mid.placeholders.at(name) is Some,
    ensures
        assigns(query, name),
{
    let names = mid.placeholders.entries();
    lemma_at_there(mid.placeholders, name);
    let n = choose|n: int| 0 <= n < names.len() && (#[trigger] names[n]).0@ == name;
    assert(had_by(names[n].1, was.inputs@.len() as int));
    assert(kept_well(names[n].1));
    let input = choose|i: usize| #[trigger] names[n].1.inputs@.contains(i);
    assert(names[n].1.by@.contains_key(input));
    lemma_giver_input(was, mid, is, query, lines, at, used, had, now, sides, steps, by, n, input);
}

/// Each input has a placeholder by a condition of its own, as no line is of the fields of two.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_given_apart(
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
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        sorts_query(query, lines, at, used),
        plain_lines(query),
        one_each(was, query),
        l.placeholders == mid.placeholders,
    ensures
        given_apart(l),
{
    let names = l.placeholders.entries();
    assert forall|n: int, a: usize, b: usize|
        #![trigger names[n].1.by@[a], names[n].1.by@[b]]
        0 <= n < names.len() && a != b && names[n].1.by@.contains_key(a)
            && names[n].1.by@.contains_key(b) implies names[n].1.by@[a] != names[n].1.by@[b] by {
        lemma_giver_input(was, mid, is, query, lines, at, used, had, now, sides, steps, by, n, a);
        lemma_giver_input(was, mid, is, query, lines, at, used, had, now, sides, steps, by, n, b);
    }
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

/// What a line gives of one event and copy of a variable, whatever the other events are.
pub(super) open spec fn own_value(ctx: Ctx, v: Text, b: Bound, i: int) -> Value {
    given_by(ctx, Map::<Text, Bound>::empty().insert(v, b), i)
}

/// What a variable is in some events depends on its own event alone.
pub(super) proof fn lemma_seen_own(ctx: Ctx, vars: Seq<Text>, p: Picks, q: Picks, v: Text)
    requires
        p.contains_key(v),
        q.contains_key(v),
        p[v] == q[v],
    ensures
        events_of(ctx, vars, p).contains_key(v) == events_of(ctx, vars, q).contains_key(v),
        events_of(ctx, vars, p).contains_key(v) ==> events_of(ctx, vars, p)[v] == events_of(
            ctx,
            vars,
            q,
        )[v],
    decreases vars.len(),
{
    if vars.len() > 0 {
        lemma_seen_own(ctx, vars.drop_last(), p, q, v);
    }
}

/// So the value that a line gives a placeholder from a field of an event is that of this event
/// alone.
pub(super) proof fn lemma_given_own(ctx: Ctx, p: Picks, v: Text, i: int)
    requires
        p.contains_key(v),
        defined(line_at(ctx.query, i)) matches Some(d) && d.1.of@ == v,
    ensures
        given_by(ctx, p, i) == own_value(ctx, v, p[v], i),
{
    let q = Map::<Text, Bound>::empty().insert(v, p[v]);
    lemma_seen_own(ctx, variables(ctx.query), p, q, v);
    let path = defined(line_at(ctx.query, i))->Some_0.1;
    assert(seen(bare_ask(ctx, p), path.of@) == seen(bare_ask(ctx, q), path.of@));
}

/// Whether the columns of an input hold what lines about its variable give of each event, by the
/// place of the line of each column, and are those that gave it the placeholders.
pub(super) open spec fn columns_own(
    l: Lowering,
    ctx: Ctx,
    chain: Chained,
    of: Lines,
    a: int,
    v: Text,
    f: Fed,
    at: Seq<int>,
) -> bool {
    &&& at.len() == f.reads.bound.len()
    &&& forall|b: Bound, k: int|
        0 <= k < at.len() ==> #[trigger] (f.reads.values)(b)[k] == own_value(ctx, v, b, at[k])
    &&& forall|k: int|
        0 <= k < at.len() ==> (defined(line_at(ctx.query, #[trigger] at[k])) matches Some(d)
            && d.1.of@ == v)
    &&& forall|n: int, k: int|
        0 <= n < l.placeholders.entries().len() && 0 <= k < at.len() && given_to(l, chain, n, a)
            && (#[trigger] f.reads.bound[k]).0@ == #[trigger] mark(l, n) ==> (of.gives)(n, a)
            == at[k]
}

/// The line of each column that `Lowering::definitions` wrote for an input.
pub(super) open spec fn lines_written(
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Seq<int>,
    at: Seq<int>,
) -> Seq<int> {
    Seq::new(by.len(), |g: int| at[condition_of(sides, steps, by[g]) as int])
}

/// Each of those lines assigns its placeholder from a field of the variable of the input, and is
/// the one that gave the input the placeholder: so the columns are as [`columns_own`] says, where
/// each holds what its line gives of one event.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_columns_own(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    l: Lowering,
    ctx: Ctx,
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
    a: int,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        had.bound@.len() == was.inputs@.len(),
        sorts_query(ctx.query, lines, at, used),
        plain_lines(ctx.query),
        one_each(was, ctx.query),
        l.placeholders == mid.placeholders,
        gives_of(of, l, chain, feds, sides, steps, by, at),
        0 <= a < chain.len(),
        chain[a].0 < was.inputs@.len(),
        ({
            let (i, f) = (chain[a].0 as int, feds[a]);
            let of_lines = lines_written(sides, steps, by.bound[i], at);
            &&& had.bound@[i]@.len() == 0
            &&& f.reads.bound.len() == now.bound@[i]@.len()
            &&& forall|k: int|
                0 <= k < f.reads.bound.len() ==> (#[trigger] f.reads.bound[k]).0
                    == now.bound@[i]@[k].0
            &&& forall|b: Bound, k: int|
                0 <= k < of_lines.len() ==> #[trigger] (f.reads.values)(b)[k] == own_value(
                    ctx,
                    was.inputs@[i].var@,
                    b,
                    of_lines[k],
                )
        }),
    ensures
        columns_own(
            l,
            ctx,
            chain,
            of,
            a,
            was.inputs@[chain[a].0 as int].var@,
            feds[a],
            lines_written(sides, steps, by.bound[chain[a].0 as int], at),
        ),
{
    let (i, f) = (chain[a].0 as int, feds[a]);
    let wrote = by.bound[i];
    let all = lines_written(sides, steps, wrote, at);
    let v = was.inputs@[i].var@;
    let len = steps.len() as int;
    assert(just_those(wrote, len, column_on(steps, i)));
    assert forall|g: int| 0 <= g < all.len() implies (defined(
        line_at(ctx.query, #[trigger] all[g]),
    ) matches Some(d) && d.1.of@ == v) by {
        let k = wrote[g];
        assert(column_on(steps, i)(k));
        assert(step_right(sides, steps.take(k), steps[k]));
        let side = sides[steps[k].side as int];
        assert(side_right(was, lines, side));
        assert(is_line(ctx.query, all[g]));
        lemma_side_defines(ctx.query, all[g], side.name@, *side.other);
        let path = defined(line_at(ctx.query, all[g]))->Some_0.1;
        assert(side.other.is == Kind::Field(path));
        let n = input_of(was, path.of@)->Some_0 as usize;
        assert(preorder(*side.other)[0] == *side.other);
        assert(reads_input(was, preorder(*side.other)[0], n));
        assert(some_reads(was, preorder(*side.other), n));
        assert(side.fields@.contains(n));
        super::fits::lemma_input_named(was, path.of@);
    }
    let names = l.placeholders.entries();
    assert forall|n: int, g: int|
        0 <= n < names.len() && 0 <= g < all.len() && given_to(l, chain, n, a) && (
        #[trigger] f.reads.bound[g]).0@ == #[trigger] mark(l, n) implies (of.gives)(n, a)
        == all[g] by {
        let k = wrote[g];
        let name = names[n].0@;
        assert(column_on(steps, i)(k));
        assert(step_right(sides, steps.take(k), steps[k]));
        let side = sides[steps[k].side as int];
        assert(now.bound@[i]@[had.bound@[i]@.len() + g].0@ == "$ph."@ + side.name@);
        lemma_same_end("$ph."@, side.name@, name);
        assert(gives_to(sides, steps, k, name, i as usize));
        assert(names[n].1.by@.contains_key(i as usize));
        assert(given_up_to(sides, steps, len, name, i as usize, names[n].1.by@[i as usize]));
        let m = choose|m: int|
            m < len && #[trigger] gives_to(sides, steps, m, name, i as usize) && condition_of(
                sides,
                steps,
                m,
            ) == names[n].1.by@[i as usize];
        assert(is_held(sides, steps, name, i as usize));
        let j = lemma_giver(sides, steps, name, i as usize);
        assert(m == j && k == j);
    }
}

/// Two texts that are one behind the same start are one.
pub(super) proof fn lemma_same_end(start: Text, a: Text, b: Text)
    requires
        start + a == start + b,
    ensures
        a == b,
{
    assert((start + a).skip(start.len() as int) =~= a);
    assert((start + b).skip(start.len() as int) =~= b);
}

/// Whether the rows of an input are told by its names: the joins are given the input itself and the
/// names of its columns, and each of them has some value on each row. That those columns are of the
/// placeholders, and of which ones, is proved ([`lemma_put_placed`]).
pub(super) open spec fn is_put(l: Lowering, chain: Chained, i: int, f: Fed) -> bool {
    &&& f.reads.input == input_at(l, chain, i)
    &&& f.names.len() == f.reads.bound.len()
    &&& forall|k: int| 0 <= k < f.names.len() ==> (#[trigger] f.names[k])@ == f.reads.bound[k].0@
    &&& has_values(f)
}

/// Whether each event of an input that the meaning has gives each column of a placeholder a value, as
/// an event whose field is absent does where it has its zero value.
pub(super) open spec fn has_values(f: Fed) -> bool {
    forall|low: Tuple, b: Bound, k: int|
        #![trigger row_is(f.reads, low, b), (f.reads.values)(b)[k]]
        row_is(f.reads, low, b) && 0 <= k < f.reads.bound.len() ==> !(one(
            (f.reads.values)(b)[k],
        ) is Missing)
}

/// The columns that `Lowering::definitions` wrote for an input are of the placeholders that the
/// lines give it, and of no other.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_put_placed(
    was: Lowering,
    mid: Lowering,
    is: Lowering,
    l: Lowering,
    lines: Seq<&Part>,
    had: Events,
    now: Events,
    sides: Seq<Side>,
    steps: Seq<Step>,
    by: Writing,
    chain: Chained,
    a: int,
    f: Fed,
)
    requires
        defined_by(was, mid, is, lines, had, now, sides, steps, by),
        was.placeholders.entries().len() == 0,
        had.bound@.len() == was.inputs@.len(),
        l.placeholders == mid.placeholders,
        0 <= a < chain.len(),
        chain[a].0 < was.inputs@.len(),
        had.bound@[chain[a].0 as int]@.len() == 0,
        f.reads.bound.len() == now.bound@[chain[a].0 as int]@.len(),
        forall|k: int|
            0 <= k < f.reads.bound.len() ==> (#[trigger] f.reads.bound[k]).0
                == now.bound@[chain[a].0 as int]@[k].0,
        is_put(l, chain, a, f),
    ensures
        placed(l, chain, a, f),
{
    let input = chain[a].0;
    let i = input as int;
    let wrote = by.bound[i];
    let names = l.placeholders.entries();
    let len = steps.len() as int;
    assert(just_those(wrote, len, column_on(steps, i)));
    assert(wrote.len() == f.reads.bound.len());
    assert forall|g: int| 0 <= g < wrote.len() implies (#[trigger] f.reads.bound[g]).0@ == "$ph."@
        + sides[steps[wrote[g]].side as int].name@ by {
        assert(by.bound[i][g] == wrote[g]);
        assert(now.bound@[i]@[had.bound@[i]@.len() + g].0@ == "$ph."@
            + sides[steps[by.bound[i][g]].side as int].name@);
    }
    assert forall|k: int| 0 <= k < f.names.len() implies (#[trigger] f.names[k])@
        == f.reads.bound[k].0@ && of_placeholder(f.names[k]@) by {
        let name = sides[steps[wrote[k]].side as int].name@;
        assert(("$ph."@ + name).take("$ph."@.len() as int) =~= "$ph."@);
        assert(f.reads.bound[k].0@ == "$ph."@ + name);
    }
    assert forall|n: int|
        0 <= n < names.len() && #[trigger] given_to(l, chain, n, a) implies exists|k: int|
        0 <= k < f.names.len() && (#[trigger] f.names[k])@ == mark(l, n) by {
        assert(given_up_to(sides, steps, len, names[n].0@, input, names[n].1.by@[input]));
        let m = choose|m: int|
            m < len && #[trigger] gives_to(sides, steps, m, names[n].0@, input) && condition_of(
                sides,
                steps,
                m,
            ) == names[n].1.by@[input];
        assert(column_on(steps, i)(m));
        let g = choose|g: int| 0 <= g < wrote.len() && wrote[g] == m;
        assert(f.names[g]@ == f.reads.bound[g].0@);
        assert(f.names[g]@ == mark(l, n));
    }
    assert forall|n: int, k: int|
        0 <= n < names.len() && 0 <= k < f.names.len() && (#[trigger] f.names[k])@
            == #[trigger] mark(l, n) implies given_to(l, chain, n, a) by {
        let side = sides[steps[wrote[k]].side as int];
        assert(f.reads.bound[k].0@ == "$ph."@ + side.name@);
        lemma_same_end("$ph."@, side.name@, names[n].0@);
        assert(column_on(steps, i)(wrote[k]));
        assert(step_right(sides, steps.take(wrote[k]), steps[wrote[k]]));
        assert(gives_to(sides, steps, wrote[k], names[n].0@, input));
        assert(has_mark(names, names[n].0@, input));
        let m = choose|m: int|
            0 <= m < names.len() && (#[trigger] names[m]).0@ == names[n].0@
                && names[m].1.by@.contains_key(input);
        assert(m == n);
    }
    assert forall|n: int, low: Tuple, b: Bound|
        #![trigger mark(l, n), row_is(f.reads, low, b)]
        0 <= n < names.len() && given_to(l, chain, n, a) && row_is(f.reads, low, b) implies !(one(
        value_at(pairs_with(f.reads.bound, (f.reads.values)(b)), mark(l, n)),
    ) is Missing) by {
        let row = pairs_with(f.reads.bound, (f.reads.values)(b));
        let k = choose|k: int|
            0 <= k < f.names.len() && (#[trigger] f.names[k])@ == #[trigger] mark(l, n);
        assert(row[k].0 == mark(l, n));
        lemma_place_there(row, mark(l, n), k);
        let m = place(row, mark(l, n));
        assert(row[m].1 == (f.reads.values)(b)[m]);
        assert(value_at(row, mark(l, n)) == row[m].1);
    }
}

/// What an input holds of a placeholder on the row of its own event is what the line that gives it
/// says of the whole choice of events: the part of `stood::says_lines` about the placeholders.
pub(super) proof fn lemma_held_own(
    l: Lowering,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    of: Lines,
    p: Picks,
    at: Seq<int>,
    n: int,
    a: int,
)
    requires
        0 <= n < l.placeholders.entries().len(),
        0 <= a < chain.len(),
        given_to(l, chain, n, a),
        placed(l, chain, a, feds[a]),
        p.contains_key(vars[a]),
        columns_own(l, ctx, chain, of, a, vars[a], feds[a], at),
    ensures
        held_of(l, feds)(n, a, p[vars[a]]) == given_by(ctx, p, (of.gives)(n, a)),
{
    let (f, v) = (feds[a], vars[a]);
    let values = (f.reads.values)(p[v]);
    let row = pairs_with(f.reads.bound, values);
    let k = choose|k: int|
        0 <= k < f.names.len() && (#[trigger] f.names[k])@ == #[trigger] mark(l, n);
    assert(row[k].0 == mark(l, n));
    lemma_place_there(row, mark(l, n), k);
    let m = place(row, mark(l, n));
    assert(f.reads.bound[m].0@ == mark(l, n));
    assert((of.gives)(n, a) == at[m]);
    assert(values[m] == own_value(ctx, v, p[v], at[m]));
    lemma_given_own(ctx, p, v, at[m]);
}

/// A name that a record has is at its place.
proof fn lemma_place_there(r: Record, name: Text, k: int)
    requires
        0 <= k < r.len(),
        r[k].0 == name,
    ensures
        0 <= place(r, name) < r.len(),
        r[place(r, name)].0 == name,
    decreases r.len(),
{
    if r.last().0 != name {
        assert(r.drop_last()[k] == r[k]);
        lemma_place_there(r.drop_last(), name, k);
    }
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
