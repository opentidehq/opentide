//! The rows of the joins of an ordinary query, from what the lowering made of its lines.
//!
//! What is proved ([`lemma_ordinary_rows`], and [`lemma_ordinary_windows`] with a tumbling or
//! hopping window in `match`): where each line of `events` assigns a placeholder from one field
//! (`$e.principal.ip = $ip`) or compares one field with a literal by `=` or `!=`
//! ([`ordinary_lines`]), the rows of the joins are the members of the section. Nothing is asked any
//! more of what the lines were handed on as (`stood::handed`): what the columns and the filters
//! that the lowering wrote are worth is proved here ([`lemma_columns_told`],
//! [`lemma_filters_told`]), and that they say what the lines do of the whole choice of events
//! ([`lemma_handed`]).
//!
//! Each column and filter of an input is asked of the event of its own variable ([`own_ask`]),
//! with the placeholders that the input has. A field has one value whatever the other events are
//! and the placeholders hold, so what a line says there is what it says of the choice
//! ([`lemma_compared_own`]).
//!
//! Premises, besides those of the theorems of `stood`: each row of an input fits what is asked of
//! its event ([`rows_fit`]), as `chained` asks of the rows of a join; the lowering reads each line
//! ([`lines_ready`]); what the joins are given is what the lowering wrote ([`fed_of`]); and no zero
//! value is asked for ([`no_zeros`]), as in a query without `match` or one with
//! `allow_zero_values = true`.
//!
//! Left out: a line that compares the fields of two events, or orders them; one that names a
//! placeholder and is no definition; functions; and the zero values of `match`.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, one, over, value_at};
use opentide_yaral::reading::{Kind, Part, Path, Query, Sign, Window as Matched};
use vstd::prelude::*;

use super::boxes::lemma_grows_on;
use super::by_window::{all_panes, all_start, one_pane, paned_right};
use super::carried::above;
use super::chosen::{all_picks, lemma_picks_named};
use super::expr::{
    covered, covered_plain, covered_truth, lemma_same_ready, lemma_same_test_ready, plain_literal,
    ready, test_ready,
};
use super::fed::{Fed, fed_right, feeds, input_right, names_right, own_of_feds, source_right};
use super::fits::{fits, grows, input_of, lemma_fits_fewer, lemma_input_named, proved_in};
use super::given::{Side, Step, says_side, side_right, step_right};
use super::handing::{
    columns_own, gives_of, lemma_columns_own, lemma_given_lines, lemma_given_own, lemma_has_lines,
    lemma_held_own, lemma_lands_all, lines_written, own_value,
};
use super::joins::{events_at, in_blocks, joined_as, pivot_of};
use super::linked::{Chained, Said, all_told, given_to, held_of, mark, placed};
use super::marked::{
    Writing, column_on, condition_of, defined_by, names_in, steps_covered, test_on, writes_told,
};
use super::matched::matched;
use super::meaning::fields::{field_value, path_type, seen};
use super::meaning::holds;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Held, Picks, asked_at, asked_of, joined, none_held,
};
use super::meaning::stages::groups::{Span, keeps, nanos, spans_of};
use super::meaning::stages::reads::variables;
use super::members::{member_of, options_of, row_of_member};
use super::paired::{Link, spine, vars_of};
use super::parts::preorder;
use super::query::{Events, Window, are_sorted, defined_from, is_bare, sorted_from};
use super::read_rows::{Reads, bare_row, bound_told, row_is, sifting_told};
use super::sifted::{pairs_with, turned_told};
use super::sorting::{
    Place, Sorting, among, filters_on, just_those, line_covered, lines_covered, placed_on,
    reads_one, reads_right, sorted_told, sorts,
};
use super::spans::{Lie, lies};
use super::stood::{
    Lines, Sifts, again_so, all_given, asks_zero, assigns, defined, defines, given_by, handed,
    handed_all, has_lines, is_joined, is_line, is_test, lemma_again, lemma_aside,
    lemma_field_worth, lemma_linked_lines, lemma_sorted_query, lemma_window_lines, line_at,
    line_holds, lines_of, of_event, one_each, plain_lines, plain_query, says_line, sifts_so,
    sorts_query, type_by,
};
use super::windowed::{any_row, clocked, feeds_paned, starts_some};
use super::{Ctx as Level, Lowering};
use crate::made::says_plan;
use crate::told::rows::within;
use crate::told::worth;

verus! {

// ---- The lines of an ordinary query
/// The field that a line compares with a literal by `=` or `!=`.
pub(super) open spec fn compared(part: Part) -> Option<Path> {
    match part.is {
        Kind::Compare(a, sign, b, _) => match a.is {
            Kind::Field(path) if of_event(path) && plain_literal(*b) && (sign is Eq
                || sign is Ne) => Some(path),
            _ => None,
        },
        _ => None,
    }
}

/// Whether each line assigns a placeholder from one field or compares one with a literal.
pub(super) open spec fn ordinary_lines(query: Query) -> bool {
    forall|i: int| #[trigger] is_test(query, i) ==> compared(line_at(query, i)) is Some
}

/// Whether `match` asks for no zero value of a placeholder.
pub(super) open spec fn no_zeros(ctx: Ctx) -> bool {
    forall|y: Text| !#[trigger] asks_zero(ctx, y)
}

/// What a line that compares a field with a literal says is of the event of its variable alone.
#[verifier::spinoff_prover]
proof fn lemma_compared_own(ctx: Ctx, p: Picks, h: Held, r: Picks, g: Held, part: Part, path: Path)
    requires
        compared(part) == Some(path),
        p.contains_key(path.of@),
        r.contains_key(path.of@),
        p[path.of@] == r[path.of@],
    ensures
        holds(asked_at(ctx, p, Map::empty(), h), part, 0) == holds(
            asked_at(ctx, r, Map::empty(), g),
            part,
            0,
        ),
{
    use super::meaning::{atom, eaches_of, grouped_side, leaf, tested, typing, value_in};

    let q = asked_at(ctx, p, Map::empty(), h);
    let u = asked_at(ctx, r, Map::empty(), g);
    super::handing::lemma_seen_own(ctx, variables(ctx.query), p, r, path.of@);
    assert(seen(q, path.of@) == seen(u, path.of@));
    assert(field_value(q, path) == field_value(u, path));
    assert(path_type(q, path) == path_type(u, path));
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(eaches_of(part) =~= Seq::empty());
        assert(grouped_side(q, *a) is None && grouped_side(q, *b) is None);
        assert(grouped_side(u, *a) is None && grouped_side(u, *b) is None);
        lemma_field_worth(q, *a, path, 1);
        lemma_field_worth(u, *a, path, 1);
        assert(value_in(q, *a, 1, None) == value_in(u, *a, 1, None));
        assert(value_in(q, *b, 1, None) == leaf(q, *b, 1, None));
        assert(value_in(u, *b, 1, None) == leaf(u, *b, 1, None));
        assert(value_in(q, *b, 1, None) == value_in(u, *b, 1, None));
        assert(typing(q, *a) == typing(u, *a));
        assert(typing(q, *b) == typing(u, *b));
        assert(tested(q, part, 0) == atom(q, part, 0, None));
        assert(tested(u, part, 0) == atom(u, part, 0, None));
    }
}

// ---- What is asked of one event
/// The choice of one event alone.
pub(super) open spec fn only(v: Text, b: Bound) -> Picks {
    Map::<Text, Bound>::empty().insert(v, b)
}

/// What the placeholders of the first `n` columns of an input hold for an event, by the line of
/// each.
pub(super) open spec fn own_held(ctx: Ctx, v: Text, b: Bound, cols: Seq<int>, n: int) -> Held
    decreases n,
{
    if n <= 0 {
        none_held()
    } else {
        let less = own_held(ctx, v, b, cols, n - 1);
        let x = defined(line_at(ctx.query, cols[n - 1]))->Some_0.0;
        Held {
            values: less.values.insert(x, own_value(ctx, v, b, cols[n - 1])),
            typed: less.typed.insert(x, type_by(ctx, only(v, b), cols[n - 1])),
            by: less.by,
        }
    }
}

/// What the lines about a variable are asked of: its event, with those placeholders.
pub(super) open spec fn own_ask(
    ctx: Ctx,
    v: Text,
    b: Bound,
    cols: Seq<int>,
    n: int,
) -> super::meaning::asked::Asked {
    asked_at(ctx, only(v, b), Map::empty(), own_held(ctx, v, b, cols, n))
}

/// Each placeholder there holds what one of the lines gives, and that of each line is there.
proof fn lemma_own_held(ctx: Ctx, v: Text, b: Bound, cols: Seq<int>, n: int)
    requires
        0 <= n <= cols.len(),
        forall|k: int|
            0 <= k < cols.len() ==> defined(line_at(ctx.query, #[trigger] cols[k])) is Some,
    ensures
        forall|k: int|
            0 <= k < n ==> own_held(ctx, v, b, cols, n).values.contains_key(
                defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0,
            ),
        forall|x: Text| #[trigger]
            own_held(ctx, v, b, cols, n).values.contains_key(x) ==> exists|k: int|
                0 <= k < n && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == x
                    && own_held(ctx, v, b, cols, n).values[x] == own_value(ctx, v, b, cols[k]),
    decreases n,
{
    if n > 0 {
        lemma_own_held(ctx, v, b, cols, n - 1);
        let less = own_held(ctx, v, b, cols, n - 1);
        let all = own_held(ctx, v, b, cols, n);
        let y = defined(line_at(ctx.query, cols[n - 1]))->Some_0.0;
        assert forall|x: Text| #[trigger] all.values.contains_key(x) implies exists|k: int|
            0 <= k < n && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == x
                && all.values[x] == own_value(ctx, v, b, cols[k]) by {
            if x == y {
                assert(all.values[x] == own_value(ctx, v, b, cols[n - 1]));
            } else {
                assert(less.values.contains_key(x));
                let k = choose|k: int|
                    0 <= k < n - 1 && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == x
                        && less.values[x] == own_value(ctx, v, b, cols[k]);
                assert(all.values[x] == own_value(ctx, v, b, cols[k]));
            }
        }
    }
}

// ---- What the lowering made of the lines
/// What `Lowering::definitions` and `Lowering::sort_lines` made of the lines: `was` is the
/// lowering before them, `mid` has the placeholders, `is` the columns and filters of
/// `definitions`, `l` those of the other lines; `none`, `had` and `now` are the lines there.
pub(super) ghost struct Made<'a, 's, 'p> {
    pub was: Lowering<'a, 's>,
    pub mid: Lowering<'a, 's>,
    pub is: Lowering<'a, 's>,
    pub l: Lowering<'a, 's>,
    pub lines: Seq<&'p Part>,
    pub at: Seq<int>,
    pub used: Seq<bool>,
    pub none: Events<'p>,
    pub had: Events<'p>,
    pub now: Events<'p>,
    pub sides: Seq<Side<'p>>,
    pub steps: Seq<Step>,
    pub by: Writing,
    pub sorting: Sorting,
}

/// Whether that is what they made of the lines of the query, each line that is no definition a
/// filter.
pub(super) open spec fn made_right(m: Made, query: Query) -> bool {
    &&& m.was.placeholders.entries().len() == 0
    &&& m.was.inputs@.len() > 0
    &&& one_each(m.was, query)
    &&& sorts_query(query, m.lines, m.at, m.used)
    &&& is_bare(m.was, m.none)
    &&& defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by)
    &&& proved_in(m.mid)
    &&& steps_covered(m.mid, m.lines, m.sides, m.steps)
    &&& sorts(m.lines, m.used, m.lines.len() as int, m.had, m.now, m.sorting)
    &&& sorted_told(m.is, m.l, m.lines, m.had, m.now, m.sorting)
    &&& reads_right(m.is, m.lines, m.had, m.now, m.sorting)
    &&& forall|n: int|
        0 <= n < m.lines.len() ==> (#[trigger] m.sorting.places[n]) is Used
            || m.sorting.places[n] is Below
}

/// The lines of the columns of an input.
pub(super) open spec fn cols_of(m: Made, i: int) -> Seq<int> {
    lines_written(m.sides, m.steps, m.by.bound[i], m.at)
}

/// The line of each filter of an input.
pub(super) open spec fn filter_line(m: Made, i: int, g: int) -> int {
    if g < m.by.filters[i].len() {
        m.at[condition_of(m.sides, m.steps, m.by.filters[i][g]) as int]
    } else {
        m.at[m.sorting.filters[i][g - m.by.filters[i].len()]]
    }
}

/// The variable of an input.
pub(super) open spec fn var_of(m: Made, i: int) -> Text {
    m.was.inputs@[i].var@
}

/// Whether what the joins are given of an input is what the lowering wrote for it: the columns
/// hold what their lines give of an event, and a filter holds where its line does of it.
pub(super) open spec fn fed_of(m: Made, ctx: Ctx, i: int, f: Fed) -> bool {
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    &&& f.reads.bound.len() == m.now.bound@[i]@.len()
    &&& forall|k: int|
        0 <= k < f.reads.bound.len() ==> #[trigger] f.reads.bound[k] == (
            m.now.bound@[i]@[k].0,
            m.now.bound@[i]@[k].1,
        )
    &&& f.tests == m.now.filters@[i]@
    &&& forall|b: Bound| #[trigger]
        (f.reads.values)(b) == cols.map_values(|e: int| own_value(ctx, v, b, e))
    &&& forall|g: int, b: Bound|
        0 <= g < f.tests.len() ==> #[trigger] (f.hold)(g, b) == holds(
            own_ask(ctx, v, b, cols, cols.len() as int),
            line_at(ctx.query, filter_line(m, i, g)),
            0,
        )
}

/// Where the rows of an input are read.
pub(super) open spec fn row_at(r: Reads, t: Tuple, b: Bound, n: int) -> Scope {
    Scope { row: over(t.row, pairs_with(r.bound, (r.values)(b)).take(n)), ..r.at }
}

/// Whether each row of an input, with the first of its placeholders, fits what is asked of its
/// event.
pub(super) open spec fn rows_fit(m: Made, ctx: Ctx, i: int, r: Reads) -> bool {
    forall|t: Tuple, b: Bound, n: int| #[trigger]
        bare_row(r, t, b) && 0 <= n <= r.bound.len() ==> fits(
            m.l,
            Level::Below(i as usize),
            own_ask(ctx, var_of(m, i), b, cols_of(m, i), n),
            r.world,
            #[trigger] row_at(r, t, b, n),
        )
}

/// Whether the lowering can read the lines of the columns and filters of an input.
pub(super) open spec fn lines_ready(m: Made, ctx: Ctx, i: int) -> bool {
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    &&& forall|b: Bound, k: int, n: int, x: Text, other: Part|
        #![trigger own_ask(ctx, v, b, cols, n), says_side(line_at(ctx.query, cols[k]), x, other)]
        0 <= k < cols.len() && 0 <= n <= k && says_side(line_at(ctx.query, cols[k]), x, other)
            ==> ready(m.l, Level::Below(i as usize), own_ask(ctx, v, b, cols, n), other, 0)
    &&& forall|b: Bound, g: int|
        0 <= g < m.now.filters@[i]@.len() ==> #[trigger] test_ready(
            m.l,
            Level::Below(i as usize),
            own_ask(ctx, v, b, cols, cols.len() as int),
            line_at(ctx.query, filter_line(m, i, g)),
            0,
        )
}

/// A line that gives an input a placeholder, or is a filter of one: of a field of its variable.
#[verifier::spinoff_prover]
proof fn lemma_step_line(m: Made, query: Query, k: int)
    requires
        made_right(m, query),
        plain_lines(query),
        0 <= k < m.steps.len(),
    ensures
        m.steps[k].side < m.sides.len(),
        m.steps[k].input < m.was.inputs@.len(),
        ({
            let side = m.sides[m.steps[k].side as int];
            let e = m.at[condition_of(m.sides, m.steps, k) as int];
            &&& side.condition < m.lines.len()
            &&& line_at(query, e) == *m.lines[side.condition as int]
            &&& is_line(query, e)
            &&& defines(query, e, side.name@)
            &&& says_side(line_at(query, e), side.name@, *side.other)
            &&& side.other.is == Kind::Field(defined(line_at(query, e))->Some_0.1)
            &&& defined(line_at(query, e))->Some_0.1.of@ == var_of(m, m.steps[k].input as int)
        }),
{
    assert(step_right(m.sides, m.steps.take(k), m.steps[k]));
    let side = m.sides[m.steps[k].side as int];
    let e = m.at[side.condition as int];
    assert(side_right(m.was, m.lines, side));
    assert(is_line(query, e));
    super::handing::lemma_side_defines(query, e, side.name@, *side.other);
    let path = defined(line_at(query, e))->Some_0.1;
    assert(defines(query, e, side.name@));
    let n = input_of(m.was, path.of@)->Some_0 as usize;
    assert(preorder(*side.other)[0] == *side.other);
    assert(super::given::reads_input(m.was, preorder(*side.other)[0], n));
    assert(super::given::some_reads(m.was, preorder(*side.other), n));
    assert(side.fields@.contains(n));
    lemma_input_named(m.was, path.of@);
}

/// What the columns of an input are worth on each of its rows: the premise `bound_told`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_columns_told(m: Made, ctx: Ctx, i: int, f: Fed)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        rows_fit(m, ctx, i, f.reads),
        lines_ready(m, ctx, i),
    ensures
        bound_told(f.reads),
{
    hide(fits);
    hide(ready);
    hide(holds);
    hide(defined);
    hide(bare_row);
    let r = f.reads;
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let wrote = m.by.bound[i];
    let ctx_at = Level::Below(i as usize);
    assert(just_those(wrote, m.steps.len() as int, column_on(m.steps, i)));
    lemma_grows_on(m.mid, m.is, m.l);
    assert forall|t: Tuple, b: Bound| #[trigger] bare_row(r, t, b) implies turned_told(
        r.world,
        r.bound,
        r.at,
        t.row,
        (r.values)(b),
    ) by {
        let values = (r.values)(b);
        assert forall|k: int, n: int|
            #![trigger r.bound[k], pairs_with(r.bound, values).take(n)]
            0 <= n <= k < r.bound.len() implies worth(
            r.world,
            r.bound[k].1,
            Scope { row: over(t.row, pairs_with(r.bound, values).take(n)), ..r.at },
            values[k],
        ) by {
            let q = own_ask(ctx, v, b, cols, n);
            let s = row_at(r, t, b, n);
            assert(fits(m.l, ctx_at, q, r.world, s));
            lemma_fits_fewer(m.is, m.l, ctx_at, q, r.world, s);
            let step = wrote[k];
            assert(column_on(m.steps, i)(step));
            lemma_step_line(m, ctx.query, step);
            let side = m.sides[m.steps[step].side as int];
            let e = cols[k];
            assert(ready(m.l, ctx_at, q, *side.other, 0));
            lemma_same_ready(m.mid, m.l, ctx_at, q, *side.other, 0);
            let path = defined(line_at(ctx.query, e))->Some_0.1;
            reveal(defined);
            lemma_field_worth(q, *side.other, path, 0);
            lemma_aside(ctx, only(v, b), own_held(ctx, v, b, cols, n), path);
            assert(values[k] == own_value(ctx, v, b, e));
            assert(super::meaning::value_in(q, *side.other, 0, None) == values[k]);
            assert(m.none.bound@[i]@.len() == 0);
            assert(m.had.bound@[i]@[m.none.bound@[i]@.len() + k].1 == r.bound[k].1);
        }
    }
}

/// The filters of an input are true where their lines hold of its event: the premise
/// `sifting_told`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_filters_told(m: Made, ctx: Ctx, i: int, f: Fed)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        rows_fit(m, ctx, i, f.reads),
        lines_ready(m, ctx, i),
    ensures
        sifting_told(f.reads, f.tests, f.hold),
{
    hide(fits);
    hide(test_ready);
    hide(holds);
    hide(defined);
    hide(bare_row);
    let r = f.reads;
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let len = cols.len() as int;
    let ctx_at = Level::Below(i as usize);
    lemma_grows_on(m.mid, m.is, m.l);
    assert forall|t: Tuple, b: Bound, g: int|
        #![trigger row_is(r, t, b), f.tests[g]]
        row_is(r, t, b) && 0 <= g < f.tests.len() implies crate::told::true_when(
        r.world,
        f.tests[g],
        Scope { row: t.row, ..r.at },
        (f.hold)(g, b),
    ) by {
        let bare = choose|bare: Tuple| #[trigger]
            bare_row(r, bare, b) && t == (Tuple {
                row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
                ..bare
            });
        let all = pairs_with(r.bound, (r.values)(b));
        assert(all.take(len) =~= all);
        let q = own_ask(ctx, v, b, cols, len);
        let s = row_at(r, bare, b, len);
        assert(s == Scope { row: t.row, ..r.at });
        assert(fits(m.l, ctx_at, q, r.world, s));
        let e = filter_line(m, i, g);
        assert(test_ready(m.l, ctx_at, q, line_at(ctx.query, e), 0));
        let wrote = m.by.filters[i];
        if g < wrote.len() {
            lemma_fits_fewer(m.is, m.l, ctx_at, q, r.world, s);
            lemma_same_test_ready(m.mid, m.l, ctx_at, q, line_at(ctx.query, e), 0);
            assert(just_those(wrote, m.steps.len() as int, test_on(m.steps, i)));
            assert(test_on(m.steps, i)(wrote[g]));
            lemma_step_line(m, ctx.query, wrote[g]);
            assert(m.none.filters@[i]@.len() == 0);
            assert(m.had.filters@[i]@[m.none.filters@[i]@.len() + g] == f.tests[g]);
        } else {
            let h = g - wrote.len();
            let sorted = m.sorting.filters[i];
            assert(just_those(sorted, m.lines.len() as int, filters_on(m.sorting.places, i)));
            let c = sorted[h];
            assert(filters_on(m.sorting.places, i)(c));
            lemma_below(m, ctx.query, i, c);
            lemma_same_test_ready(m.is, m.l, ctx_at, q, line_at(ctx.query, e), 0);
            assert(m.now.filters@[i]@[m.had.filters@[i]@.len() + h] == f.tests[g]);
        }
    }
}

/// Whether the variable of each field that is compared is one of the inputs.
pub(super) open spec fn finds_inputs(l: Lowering, query: Query) -> bool {
    forall|i: int| #[trigger]
        is_test(query, i) ==> (compared(line_at(query, i)) matches Some(path) ==> (input_of(
            l,
            path.of@,
        ) matches Some(n) && 0 <= n <= usize::MAX))
}

/// A test that was sorted below an input is of a field of its variable, and stands on it alone.
#[verifier::spinoff_prover]
proof fn lemma_below(m: Made, query: Query, i: int, c: int)
    requires
        made_right(m, query),
        ordinary_lines(query),
        finds_inputs(m.was, query),
        0 <= i < m.was.inputs@.len(),
        0 <= c < m.lines.len(),
        filters_on(m.sorting.places, i)(c),
    ensures
        line_at(query, m.at[c]) == *m.lines[c],
        is_test(query, m.at[c]),
        m.sorting.places[c] is Below,
        m.sorting.places[c]->Below_0[0] == i,
        compared(*m.lines[c]) matches Some(path) && path.of@ == var_of(m, i),
{
    let part = *m.lines[c];
    let e = m.at[c];
    assert(is_line(query, e) && line_at(query, e) == part);
    assert(!(m.sorting.places[c] is Used));
    assert(!m.used[c]);
    assert(is_test(query, e));
    let path = compared(part)->Some_0;
    let on = m.sorting.places[c]->Below_0;
    assert(among(on, i));
    assert(placed_on(m.is, part, on));
    lemma_same_variable(m, path.of@);
    lemma_input_named(m.was, path.of@);
    let n = input_of(m.was, path.of@)->Some_0 as usize;
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        lemma_first_side(part, *a);
        let k = choose|k: int| 0 <= k < preorder(part).len() && preorder(part)[k] == *a;
        assert(super::given::reads_input(m.is, preorder(part)[k], n));
        assert(super::given::some_reads(m.is, preorder(part), n));
    }
    assert(on == seq![n]);
}

/// The left side of a comparison is a part of it.
proof fn lemma_first_side(part: Part, a: Part)
    requires
        part.is matches Kind::Compare(b, _, _, _) && *b == a,
    ensures
        exists|k: int| 0 <= k < preorder(part).len() && preorder(part)[k] == a,
{
    use super::parts::{children, lemma_child_below, preorders_under};

    let all = children(part);
    assert(all.len() == 2 && all[0] == a);
    lemma_child_below(part, 0);
    lemma_child_below(part, 1);
    assert(preorders_under(part, 0) =~= Seq::empty());
    assert(preorders_under(part, 1) =~= preorders_under(part, 0) + preorder(all[0]));
    assert(preorders_under(part, 1) =~= preorder(a));
    assert(preorders_under(part, 2) =~= preorders_under(part, 1) + preorder(all[1]));
    assert(preorder(part) == seq![part] + preorders_under(part, 2));
    assert(preorder(a) == seq![a] + preorders_under(a, children(a).len()));
    assert(preorder(part)[1] == a);
}

/// A variable is the same input before and after `definitions`.
proof fn lemma_same_variable(m: Made, variable: Text)
    requires
        defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by),
        steps_covered(m.mid, m.lines, m.sides, m.steps),
    ensures
        input_of(m.is, variable) == input_of(m.was, variable),
{
    assert(grows(m.mid, m.is));
    assert forall|i: int| 0 <= i < m.was.inputs@.len() implies (#[trigger] m.is.inputs@[i]).var
        == m.was.inputs@[i].var by {
        assert(super::fits::input_grows(m.mid.inputs@[i], m.is.inputs@[i]));
    }
    super::fits::lemma_same_input(m.was.inputs@, m.is.inputs@, variable, 0);
}

// ---- What the lines were handed on as
/// Which line each filter of the joins is of, and which gave each input a placeholder.
pub(super) open spec fn lines_from(m: Made, l: Lowering, chain: Chained) -> Lines {
    Lines {
        filters: |a: int, g: int|
            if g < m.by.filters[chain[a].0 as int].len() {
                Sifts::Again(filter_line(m, chain[a].0 as int, g))
            } else {
                Sifts::Line(filter_line(m, chain[a].0 as int, g))
            },
        pairs: |n: int| 0,
        wheres: |a: int, g: int| 0,
        gives: |n: int, a: int| m.at[l.placeholders.entries()[n].1.by@[chain[a].0] as int],
    }
}

/// Whether the joins are of the inputs, each once, with what the lowering wrote for it and no
/// condition.
pub(super) open spec fn joins_all(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
) -> bool {
    &&& l.placeholders == m.mid.placeholders
    &&& vars.len() == chain.len()
    &&& feds.len() == chain.len()
    &&& forall|k: usize| k < m.was.inputs@.len() ==> #[trigger] is_joined(chain, k)
    &&& forall|a: int|
        0 <= a < chain.len() ==> (#[trigger] chain[a]).0 < m.was.inputs@.len() && chain[a].1@.len()
            == 0 && vars[a] == var_of(m, chain[a].0 as int) && fed_of(
            m,
            ctx,
            chain[a].0 as int,
            feds[a],
        ) && placed(l, chain, a, feds[a])
}

/// The column of each line is named by its placeholder.
proof fn lemma_col_named(m: Made, ctx: Ctx, i: int, f: Fed, k: int)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        fed_of(m, ctx, i, f),
        0 <= k < cols_of(m, i).len(),
    ensures
        f.reads.bound.len() == cols_of(m, i).len(),
        defined(line_at(ctx.query, cols_of(m, i)[k])) is Some,
        defined(line_at(ctx.query, cols_of(m, i)[k]))->Some_0.1.of@ == var_of(m, i),
        f.reads.bound[k].0@ == "$ph."@ + defined(line_at(ctx.query, cols_of(m, i)[k]))->Some_0.0,
{
    hide(defined);
    let wrote = m.by.bound[i];
    assert(just_those(wrote, m.steps.len() as int, column_on(m.steps, i)));
    assert(column_on(m.steps, i)(wrote[k]));
    lemma_step_line(m, ctx.query, wrote[k]);
    assert(m.none.bound@[i]@.len() == 0);
    assert(m.had.bound@[i]@[m.none.bound@[i]@.len() + k].0@ == "$ph."@
        + m.sides[m.steps[wrote[k]].side as int].name@);
}

/// A filter that compares a field with a placeholder that the input has says so of the choice.
#[verifier::spinoff_prover]
proof fn lemma_again_says(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    p: Picks,
    a: int,
    g: int,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        all_given(ctx, p),
        0 <= a < chain.len(),
        p.contains_key(vars[a]),
        0 <= g < m.by.filters[chain[a].0 as int].len(),
        super::handing::given_lines(l, ctx.query, chain, feds, lines_from(m, l, chain), m.by),
        columns_own(
            l,
            ctx,
            chain,
            lines_from(m, l, chain),
            a,
            vars[a],
            feds[a],
            cols_of(m, chain[a].0 as int),
        ),
        g < feds[a].tests.len(),
    ensures
        sifts_so(
            l,
            ctx,
            chain,
            lines_from(m, l, chain),
            p,
            a,
            (lines_from(m, l, chain).filters)(a, g),
            (feds[a].hold)(g, p[vars[a]]),
        ),
{
    hide(defined);
    hide(holds);
    hide(given_by);
    hide(defined_by);
    hide(sorted_told);
    hide(reads_right);
    hide(sorts);
    let of = lines_from(m, l, chain);
    let i = chain[a].0 as int;
    let (v, f, cols) = (vars[a], feds[a], cols_of(m, i));
    let b = p[v];
    let len = cols.len() as int;
    let names = l.placeholders.entries();
    let j = filter_line(m, i, g);
    let wrote = m.by.filters[i];
    assert(just_those(wrote, m.steps.len() as int, test_on(m.steps, i))) by {
        reveal(defined_by);
    }
    assert(test_on(m.steps, i)(wrote[g]));
    lemma_step_line(m, ctx.query, wrote[g]);
    assert((of.filters)(a, g) == Sifts::Again(j));
    assert(super::handing::again_of(l, ctx.query, chain, a, (of.filters)(a, g)));
    let n = choose|n: int|
        0 <= n < names.len() && #[trigger] given_to(l, chain, n, a) && defines(
            ctx.query,
            j,
            names[n].0@,
        );
    let x = names[n].0@;
    assert(placed(l, chain, a, f));
    let k = choose|k: int|
        0 <= k < f.names.len() && (#[trigger] f.names[k])@ == #[trigger] mark(l, n);
    assert(m.none.bound@[i]@.len() == 0 && f.reads.bound.len() == cols.len()) by {
        reveal(defined_by);
        reveal(sorts);
    }
    lemma_col_named(m, ctx, i, f, k);
    super::handing::lemma_same_end("$ph."@, defined(line_at(ctx.query, cols[k]))->Some_0.0, x);
    assert forall|h: int| 0 <= h < len implies defined(
        line_at(ctx.query, #[trigger] cols[h]),
    ) is Some by {
        lemma_col_named(m, ctx, i, f, h);
    }
    lemma_own_held(ctx, v, b, cols, len);
    let held = own_held(ctx, v, b, cols, len);
    assert(held.values.contains_key(x));
    let h = choose|h: int|
        0 <= h < len && defined(line_at(ctx.query, #[trigger] cols[h]))->Some_0.0 == x
            && held.values[x] == own_value(ctx, v, b, cols[h]);
    lemma_col_named(m, ctx, i, f, h);
    assert(f.reads.bound[h].0@ == mark(l, n));
    assert((of.gives)(n, a) == cols[h]);
    assert(defines(ctx.query, cols[h], x));
    lemma_given_own(ctx, p, v, cols[h]);
    assert(!(one(held.values[x]) is Missing));
    lemma_again(ctx, only(v, b), held, j, x);
    lemma_given_own(ctx, p, v, j);
    assert(own_value(ctx, v, b, j) == given_by(ctx, only(v, b), j));
    assert(again_so(l, ctx, chain, of, p, a, j, (f.hold)(g, b), n));
}

/// A filter that compares a field with a literal says so of the choice.
#[verifier::spinoff_prover]
proof fn lemma_line_says(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    p: Picks,
    a: int,
    g: int,
)
    requires
        made_right(m, ctx.query),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        0 <= a < chain.len(),
        p.contains_key(vars[a]),
        m.by.filters[chain[a].0 as int].len() <= g < feds[a].tests.len(),
    ensures
        sifts_so(
            l,
            ctx,
            chain,
            lines_from(m, l, chain),
            p,
            a,
            (lines_from(m, l, chain).filters)(a, g),
            (feds[a].hold)(g, p[vars[a]]),
        ),
{
    hide(holds);
    hide(compared);
    hide(sorted_told);
    hide(reads_right);
    let i = chain[a].0 as int;
    let (v, f, cols) = (vars[a], feds[a], cols_of(m, i));
    let b = p[v];
    let j = filter_line(m, i, g);
    let sorted = m.sorting.filters[i];
    let h = g - m.by.filters[i].len();
    assert(m.none.filters@[i]@.len() == 0);
    assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
    assert(just_those(sorted, m.lines.len() as int, filters_on(m.sorting.places, i)));
    let c = sorted[h];
    assert(filters_on(m.sorting.places, i)(c));
    lemma_below(m, ctx.query, i, c);
    let path = compared(*m.lines[c])->Some_0;
    let held = own_held(ctx, v, b, cols, cols.len() as int);
    lemma_compared_own(
        ctx,
        only(v, b),
        held,
        p,
        member_of(ctx, p).held,
        line_at(ctx.query, j),
        path,
    );
    assert((f.hold)(g, b) == line_holds(ctx, p, j));
    assert(says_line(ctx, p, j, (f.hold)(g, b)));
}

/// The lines that assign placeholders are what the joins have of them, and no line is left out.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_handed_has(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        no_zeros(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
    ensures
        super::handing::given_lines(l, ctx.query, chain, feds, lines_from(m, l, chain), m.by),
        has_lines(l, m.now, ctx, chain, feds, lines_from(m, l, chain)),
{
    hide(holds);
    hide(defined);
    hide(given_by);
    hide(has_lines);
    hide(super::handing::given_lines);
    hide(reads_right);
    hide(sorted_told);
    hide(placed);
    hide(defined_by);
    hide(sorts);
    hide(steps_covered);
    hide(one_each);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(sorts_query);
    hide(proved_in);
    hide(super::sorting::lands_all);
    let of = lines_from(m, l, chain);
    let query = ctx.query;
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    lemma_gives(m, ctx, l, chain, vars, feds);
    lemma_given_lines(
        m.was,
        m.mid,
        m.is,
        l,
        query,
        m.lines,
        m.at,
        m.used,
        m.none,
        m.had,
        m.sides,
        m.steps,
        m.by,
        chain,
        feds,
        of,
    );
    lemma_lands_all(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by);
    assert(lines_of(of, m.sorting, m.at, chain, feds, m.had, m.now)) by {
        assert forall|a: int, g: int|
            0 <= a < chain.len() && 0 <= g
                < m.sorting.filters[chain[a].0 as int].len() implies m.had.filters@[chain[a].0 as int]@.len()
            + g < feds[a].tests.len() && (of.filters)(
            a,
            m.had.filters@[chain[a].0 as int]@.len() + g,
        ) == Sifts::Line(m.at[#[trigger] m.sorting.filters[chain[a].0 as int][g]]) by {
            let i = chain[a].0 as int;
            assert(fed_of(m, ctx, i, feds[a]));
            assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len()
                + m.sorting.filters[i].len());
        }
    }
    lemma_has_lines(
        m.is,
        l,
        ctx,
        m.lines,
        m.at,
        m.used,
        m.had,
        m.now,
        m.sorting,
        m.by,
        chain,
        feds,
        of,
    );
}

/// The filters of an input are those of `definitions` and then the sorted lines.
proof fn lemma_sorted_sizes(m: Made)
    requires
        defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by),
        is_bare(m.was, m.none),
        sorts(m.lines, m.used, m.lines.len() as int, m.had, m.now, m.sorting),
        m.none.filters@.len() == m.was.inputs@.len(),
        m.had.filters@.len() == m.was.inputs@.len(),
        forall|n: int|
            0 <= n < m.lines.len() ==> (#[trigger] m.sorting.places[n]) is Used
                || m.sorting.places[n] is Below,
    ensures
        m.now.bound == m.had.bound,
        m.sorting.filters.len() == m.was.inputs@.len(),
        forall|i: int|
            #![trigger m.sorting.filters[i]]
            0 <= i < m.was.inputs@.len() ==> m.now.filters@[i]@.len() == m.had.filters@[i]@.len()
                + m.sorting.filters[i].len(),
        m.sorting.pairs.len() == 0,
        m.sorting.wheres.len() == 0,
        m.now.pairs@.len() == 0,
        m.now.wheres@.len() == 0,
{
    lemma_no_others(m);
}

/// The columns of an input are of the lines that gave it the placeholders.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_handed_columns(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    a: int,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        no_zeros(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        0 <= a < chain.len(),
    ensures
        columns_own(
            l,
            ctx,
            chain,
            lines_from(m, l, chain),
            a,
            vars[a],
            feds[a],
            cols_of(m, chain[a].0 as int),
        ),
{
    hide(holds);
    hide(defined);
    hide(given_by);
    hide(reads_right);
    hide(sorted_told);
    hide(placed);
    hide(defined_by);
    hide(sorts);
    hide(steps_covered);
    hide(one_each);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(sorts_query);
    hide(proved_in);
    hide(columns_own);
    let of = lines_from(m, l, chain);
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    let i = chain[a].0 as int;
    assert(m.none.bound@[i]@.len() == 0);
    assert(fed_of(m, ctx, i, feds[a]));
    assert(gives_of(of, l, chain, feds, m.sides, m.steps, m.by, m.at)) by {
        lemma_gives(m, ctx, l, chain, vars, feds);
    }
    let cols = cols_of(m, i);
    assert forall|b: Bound, k: int| 0 <= k < cols.len() implies #[trigger] (feds[a].reads.values)(
        b,
    )[k] == own_value(ctx, m.was.inputs@[i].var@, b, cols[k]) by {}
    lemma_columns_own(
        m.was,
        m.mid,
        m.is,
        l,
        ctx,
        m.lines,
        m.at,
        m.used,
        m.none,
        m.had,
        m.sides,
        m.steps,
        m.by,
        chain,
        feds,
        of,
        a,
    );
}

/// Which line gave each placeholder, and which each filter of `definitions` is of.
proof fn lemma_gives(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
)
    requires
        joins_all(m, ctx, l, chain, vars, feds),
        m.had.filters@.len() == m.was.inputs@.len(),
        m.sorting.filters.len() == m.was.inputs@.len(),
        forall|i: int|
            0 <= i < m.was.inputs@.len() ==> (#[trigger] m.had.filters@[i])@.len()
                == m.by.filters[i].len(),
        forall|i: int|
            #![trigger m.sorting.filters[i]]
            0 <= i < m.was.inputs@.len() ==> m.now.filters@[i]@.len() == m.had.filters@[i]@.len()
                + m.sorting.filters[i].len(),
    ensures
        gives_of(lines_from(m, l, chain), l, chain, feds, m.sides, m.steps, m.by, m.at),
{
    hide(placed);
    hide(holds);
    let of = lines_from(m, l, chain);
    assert forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < m.by.filters[chain[a].0 as int].len() implies g
        < feds[a].tests.len() && #[trigger] (of.filters)(a, g) == Sifts::Again(
        m.at[condition_of(m.sides, m.steps, m.by.filters[chain[a].0 as int][g]) as int],
    ) by {
        let i = chain[a].0 as int;
        assert(fed_of(m, ctx, i, feds[a]));
        assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
        assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
    }
}

/// The lines were handed on to the joins for a choice of events: the premise `stood::handed`, from
/// what the lowering made of them.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(super) proof fn lemma_handed(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
    p: Picks,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        no_zeros(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        x.held == held_of(l, feds),
        all_given(ctx, p),
        forall|a: int| 0 <= a < vars.len() ==> p.contains_key(#[trigger] vars[a]),
    ensures
        handed(l, m.now, ctx, chain, vars, feds, x, lines_from(m, l, chain), p),
{
    hide(holds);
    hide(defined);
    hide(given_by);
    hide(sifts_so);
    hide(says_line);
    hide(has_lines);
    hide(all_given);
    hide(made_right);
    hide(placed);
    hide(fed_of);
    hide(columns_own);
    hide(defines);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    let of = lines_from(m, l, chain);
    let query = ctx.query;
    let names = l.placeholders.entries();
    lemma_handed_has(m, ctx, l, chain, vars, feds);
    assert(m.now.pairs@.len() == 0) by {
        reveal(made_right);
        lemma_no_others(m);
    }
    assert forall|a: int, k: int|
        0 <= a < chain.len() && 0 <= k < feds[a].tests.len() implies sifts_so(
        l,
        ctx,
        chain,
        of,
        p,
        a,
        (of.filters)(a, k),
        #[trigger] (feds[a].hold)(k, p[vars[a]]),
    ) by {
        lemma_handed_columns(m, ctx, l, chain, vars, feds, a);
        if k < m.by.filters[chain[a].0 as int].len() {
            lemma_again_says(m, ctx, l, chain, vars, feds, p, a, k);
        } else {
            lemma_line_says(m, ctx, l, chain, vars, feds, p, a, k);
        }
    }
    assert forall|n: int, a: int|
        0 <= n < names.len() && 0 <= a < chain.len() && #[trigger] given_to(
            l,
            chain,
            n,
            a,
        ) implies defines(query, (of.gives)(n, a), names[n].0@) && (x.held)(n, a, p[vars[a]])
        == given_by(ctx, p, (of.gives)(n, a)) by {
        assert(placed(l, chain, a, feds[a]));
        lemma_handed_columns(m, ctx, l, chain, vars, feds, a);
        lemma_held_own(l, ctx, chain, vars, feds, of, p, cols_of(m, chain[a].0 as int), n, a);
    }
}

/// The inputs are as many before and after `definitions`, each with its lists.
proof fn lemma_same_sizes(m: Made)
    requires
        defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by),
        steps_covered(m.mid, m.lines, m.sides, m.steps),
        is_bare(m.was, m.none),
    ensures
        m.is.inputs@.len() == m.was.inputs@.len(),
        m.none.filters@.len() == m.was.inputs@.len(),
        m.none.bound@.len() == m.was.inputs@.len(),
        m.had.filters@.len() == m.was.inputs@.len(),
        m.had.bound@.len() == m.was.inputs@.len(),
        forall|i: int|
            0 <= i < m.was.inputs@.len() ==> (#[trigger] m.had.filters@[i])@.len()
                == m.by.filters[i].len(),
        forall|i: int|
            0 <= i < m.was.inputs@.len() ==> (#[trigger] m.had.bound@[i])@.len()
                == m.by.bound[i].len(),
{
    assert(grows(m.mid, m.is));
    assert forall|i: int| 0 <= i < m.was.inputs@.len() implies (#[trigger] m.had.filters@[i])@.len()
        == m.by.filters[i].len() by {
        assert(m.none.filters@[i]@.len() == 0);
    }
    assert forall|i: int| 0 <= i < m.was.inputs@.len() implies (#[trigger] m.had.bound@[i])@.len()
        == m.by.bound[i].len() by {
        assert(m.none.bound@[i]@.len() == 0);
    }
}

/// No line is a key or a condition of the joins.
proof fn lemma_no_others(m: Made)
    requires
        defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by),
        is_bare(m.was, m.none),
        sorts(m.lines, m.used, m.lines.len() as int, m.had, m.now, m.sorting),
        forall|n: int|
            0 <= n < m.lines.len() ==> (#[trigger] m.sorting.places[n]) is Used
                || m.sorting.places[n] is Below,
    ensures
        m.sorting.pairs.len() == 0,
        m.sorting.wheres.len() == 0,
        m.now.pairs@.len() == 0,
        m.now.wheres@.len() == 0,
{
    let key = |i: int| m.sorting.places[i] is Key;
    let other = |i: int| m.sorting.places[i] is Where;
    if m.sorting.pairs.len() > 0 {
        assert(m.sorting.places[m.sorting.pairs[0]] is Key);
    }
    if m.sorting.wheres.len() > 0 {
        assert(m.sorting.places[m.sorting.wheres[0]] is Where);
    }
}

// ---- The rows of the joins
/// What is asked of each input beside its lines: its source, its columns, its names, that its
/// rows fit what is asked of their events, and that the lowering reads its lines.
pub(super) open spec fn inputs_right(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
) -> bool {
    forall|a: int|
        0 <= a < feds.len() ==> {
            let (i, f) = (chain[a].0 as int, #[trigger] feds[a]);
            &&& source_right(ctx, keep, vars[a], f.reads, f.base)
            &&& input_right(ctx, vars[a], f.reads)
            &&& names_right(f)
            &&& rows_fit(m, ctx, i, f.reads)
            &&& lines_ready(m, ctx, i)
        }
}

/// The rows of the joins of an ordinary query are the members of its section.
pub(super) proof fn lemma_ordinary_rows(
    m: Made,
    l: Lowering,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    links: Seq<Link>,
    feds: Seq<Fed>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        no_zeros(ctx),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars_of(links), feds),
        inputs_right(m, ctx, keep, chain, vars_of(links), feds),
        forall|q: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(q) ==> all_given(ctx, q),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        0 < links.len(),
        chain.len() == links.len(),
        forall|i: int|
            0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && feds[i].reads.world
                == w && feds[i].reads.at == s,
        joined_as(l, m.now, None, chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        x.held == held_of(l, feds),
        all_told(l, m.now, None, chain, vars_of(links), w, s, own_of_feds(feds), x),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own_of_feds(feds)),
        ),
{
    let vars = vars_of(links);
    let of = lines_from(m, l, chain);
    lemma_all_fed(m, ctx, keep, l, chain, vars, feds);
    lemma_all_handed(m, ctx, keep, l, chain, vars, feds, x);
    lemma_linked_lines(l, m.now, chain, w, s, x, of, ctx, keep, links, feds, j, p, at);
}

/// Each input is as the joins ask.
pub(super) proof fn lemma_all_fed(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
)
    requires
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        inputs_right(m, ctx, keep, chain, vars, feds),
    ensures
        forall|a: int| 0 <= a < feds.len() ==> fed_right(ctx, keep, vars[a], #[trigger] feds[a]),
{
    hide(made_right);
    hide(joins_all);
    hide(inputs_right);
    hide(fed_right);
    hide(plain_lines);
    hide(ordinary_lines);
    hide(finds_inputs);
    assert forall|a: int| 0 <= a < feds.len() implies fed_right(
        ctx,
        keep,
        vars[a],
        #[trigger] feds[a],
    ) by {
        lemma_one_fed(m, ctx, keep, l, chain, vars, feds, a);
    }
}

/// One input is.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
proof fn lemma_one_fed(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    a: int,
)
    requires
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        inputs_right(m, ctx, keep, chain, vars, feds),
        0 <= a < feds.len(),
    ensures
        fed_right(ctx, keep, vars[a], feds[a]),
{
    hide(made_right);
    hide(rows_fit);
    hide(lines_ready);
    hide(source_right);
    hide(input_right);
    hide(names_right);
    hide(bound_told);
    hide(sifting_told);
    hide(fed_of);
    hide(placed);
    hide(plain_lines);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(is_joined);
    let i = chain[a].0 as int;
    let f = feds[a];
    assert(fed_of(m, ctx, i, f));
    lemma_columns_told(m, ctx, i, f);
    lemma_filters_told(m, ctx, i, f);
}

/// The lines were handed on for each choice of events.
#[verifier::rlimit(80)]
proof fn lemma_all_handed(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    x: Said,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        no_zeros(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        x.held == held_of(l, feds),
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> all_given(ctx, q),
    ensures
        handed_all(l, m.now, ctx, keep, chain, vars, feds, x, lines_from(m, l, chain)),
{
    hide(made_right);
    hide(joins_all);
    hide(all_given);
    hide(handed);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(no_zeros);
    hide(held_of);
    hide(all_picks);
    hide(lines_from);
    let every = all_picks(vars, options_of(ctx, keep));
    let of = lines_from(m, l, chain);
    assert forall|q: Picks| #[trigger] every.contains(q) implies all_given(ctx, q) && handed(
        l,
        m.now,
        ctx,
        chain,
        vars,
        feds,
        x,
        of,
        q,
    ) by {
        let k = choose|k: int| 0 <= k < every.len() && every[k] == q;
        lemma_picks_named(vars, options_of(ctx, keep), k);
        assert forall|a: int| 0 <= a < vars.len() implies q.contains_key(#[trigger] vars[a]) by {
            assert(vars.to_set().contains(vars[a]));
            assert(q.dom().contains(vars[a]));
        }
        lemma_handed(m, ctx, l, chain, vars, feds, x, q);
    }
}

/// What the windows ask of the inputs beside that: `by_window::paned_right` without `fed_right`.
pub(super) open spec fn paned_else(
    l: Lowering,
    chain: Chained,
    window: Window,
    w: World,
    s: Scope,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
) -> bool {
    &&& feds.len() == links.len()
    &&& panes.len() == links.len()
    &&& in_blocks(window)
    &&& 0 < window.seconds
    &&& nanos(window.seconds as int) <= i64::MAX
    &&& asked.seconds == Some(window.seconds)
    &&& lies(ctx.base.env, asked, lie)
    &&& w.env == ctx.base.env
    &&& forall|i: int|
        0 <= i < links.len() ==> {
            &&& feeds_paned(#[trigger] feds[i], panes[i], window.seconds as int, links[i].plan)
            &&& clocked(ctx, links[i].var, feds[i], panes[i])
            &&& feds[i].reads.world == w
            &&& feds[i].reads.at == s
            &&& feds[i].reads.input == super::linked::input_at(l, chain, i)
            &&& panes[i] == if events_at(l, chain[i].0 as int) {
                Some(lie)
            } else {
                None
            }
        }
}

/// The same with a tumbling or hopping window in `match`: the rows of each window are the members
/// for it.
pub(super) proof fn lemma_ordinary_windows(
    m: Made,
    l: Lowering,
    window: Window,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: Ctx,
    asked: Matched,
    lie: Lie,
    sp: Span,
    links: Seq<Link>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        no_zeros(ctx),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars_of(links), feds),
        forall|q: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keeps(ctx, Some(sp)))).contains(q)
                ==> all_given(ctx, q),
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        0 < links.len(),
        chain.len() == links.len(),
        pivot_of(window.kind) is None,
        inputs_right(m, ctx, any_row(), chain, vars_of(links), feds),
        paned_else(l, chain, window, w, s, ctx, asked, lie, links, feds, panes),
        spans_of(ctx, asked).contains(sp),
        joined_as(l, m.now, Some(window), chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        x.held == held_of(l, feds),
        all_told(l, m.now, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows.filter(|t: Tuple| all_start(feds, panes, sp.start)(links.len() as int, t)),
            joined(ctx, keeps(ctx, Some(sp))),
            row_of_member(ctx, vars_of(links), one_pane(feds, panes, sp.start)),
        ) && forall|i: int, k: int|
            0 <= i < rows.len() && 0 <= k < links.len() && #[trigger] panes[k] is Some
                ==> all_start(feds, panes, sp.start)(links.len() as int, #[trigger] rows[i]) == (
            value_at(rows[i].row, above(super::linked::input_at(l, chain, k), "$ws"@))
                == Value::Time(sp.start)) && starts_some(
                ctx,
                asked,
                value_at(rows[i].row, above(super::linked::input_at(l, chain, k), "$ws"@)),
            ),
{
    let keep = keeps(ctx, Some(sp));
    let vars = vars_of(links);
    let of = lines_from(m, l, chain);
    lemma_all_fed(m, ctx, any_row(), l, chain, vars, feds);
    lemma_all_handed(m, ctx, keep, l, chain, vars, feds, x);
    assert(paned_right(l, chain, window, w, s, ctx, asked, lie, links, feds, panes)) by {
        assert forall|i: int| 0 <= i < links.len() implies fed_right(
            ctx,
            any_row(),
            links[i].var,
            #[trigger] feds[i],
        ) by {
            assert(vars[i] == links[i].var);
        }
    }
    lemma_window_lines(
        l,
        m.now,
        window,
        chain,
        w,
        s,
        x,
        of,
        ctx,
        asked,
        lie,
        sp,
        links,
        feds,
        panes,
        j,
        p,
        at,
    );
}

// ---- What `Lowering::events` gives
/// An ordinary line is of a kind that is proved.
proof fn lemma_line_covered(part: Part)
    requires
        compared(part) is Some || defined(part) is Some,
    ensures
        covered_truth(part, 0),
        line_covered(part),
{
    use super::boxes::{simple, simple_one};
    use super::parts::children;

    if let Kind::Compare(a, sign, b, _) = part.is {
        assert(children(*a) =~= Seq::empty());
        assert(children(*b) =~= Seq::empty());
        assert(children(part) =~= seq![*a, *b]);
        assert(simple_one(*a) && simple_one(*b));
        assert(simple(*a));
        assert(simple(*b));
        assert(simple(part));
        assert(covered_plain(*a, 1) && covered_plain(*b, 1));
        assert(covered_plain(*a, 0) && covered_plain(*b, 0));
        assert(super::compare::covered(part, 0));
    }
}

/// A test of an ordinary query reads one input, no variable and no group of fields.
proof fn lemma_reads_one(l: Lowering, part: Part)
    requires
        compared(part) matches Some(path) && input_of(l, path.of@) matches Some(n) && 0 <= n
            <= usize::MAX,
    ensures
        reads_one(l, part),
{
    use super::parts::{children, preorders_under};

    if let Kind::Compare(a, _, b, _) = part.is {
        let all = preorder(part);
        lemma_first_side(part, *a);
        assert(children(*a) =~= Seq::empty());
        assert(children(*b) =~= Seq::empty());
        assert(children(part) =~= seq![*a, *b]);
        super::parts::lemma_child_below(part, 0);
        super::parts::lemma_child_below(part, 1);
        assert(preorder(*a) =~= seq![*a]);
        assert(preorder(*b) =~= seq![*b]);
        assert(preorders_under(part, 0) =~= Seq::empty());
        assert(preorders_under(part, 1) =~= seq![*a]);
        assert(preorders_under(part, 2) =~= seq![*a, *b]);
        assert(all =~= seq![part, *a, *b]);
        assert(names_in(all).len() == 0) by {
            reveal_with_fuel(names_in, 4);
            assert(all.drop_last() =~= seq![part, *a]);
            assert(all.drop_last().drop_last() =~= seq![part]);
            assert(all.drop_last().drop_last().drop_last() =~= Seq::empty());
        }
        let path = compared(part)->Some_0;
        let n = input_of(l, path.of@)->Some_0 as usize;
        assert(super::given::reads_input(l, all[1], n));
        assert(super::given::some_reads(l, all, n));
    }
}

/// What `Lowering::events` gives for an ordinary query is what the theorems ask
/// ([`made_right`]): the columns and filters that the joins get are those that the lines were made
/// into, and no line is a key or a condition.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_events_made(l: Lowering, is: Lowering, query: Query, r: Events)
    requires
        are_sorted(l, is, query.events@, r),
        proved_in(l),
        l.inputs@.len() > 0,
        l.placeholders.entries().len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        one_each(l, query),
        finds_inputs(l, query),
    ensures
        exists|m: Made| #[trigger]
            made_right(m, query) && m.l == is && m.now == r && m.was.inputs == l.inputs
                && finds_inputs(m.was, query),
{
    hide(covered_truth);
    hide(line_covered);
    hide(compared);
    hide(defined);
    hide(writes_told);
    hide(grows);
    hide(reads_one);
    let (mid, lines, used, had) = choose|
        mid: Lowering,
        lines: Seq<&Part>,
        used: Seq<bool>,
        had: Events,
    | #[trigger]
        sorted_from(l, mid, is, query.events@, lines, used, had, r);
    let at = lemma_sorted_query(l, mid, is, query, lines, used, had, r);
    let (from, none) = choose|from: Lowering, none: Events| #[trigger]
        defined_from(l, from, mid, lines, none, had);
    let (marked, sides, steps, by) = choose|
        marked: Lowering,
        sides: Seq<Side>,
        steps: Seq<Step>,
        by: Writing,
    | #[trigger]
        defined_by(from, marked, mid, lines, none, had, sides, steps, by);
    let sorting = choose|sorting: Sorting| #[trigger]
        sorts(lines, used, lines.len() as int, had, r, sorting) && (lines_covered(mid, lines, used)
            ==> sorted_told(mid, is, lines, had, r, sorting) && reads_right(
            mid,
            lines,
            had,
            r,
            sorting,
        ));
    assert forall|n: int| 0 <= n < lines.len() implies covered_truth(*#[trigger] lines[n], 0)
        && line_covered(*lines[n]) by {
        assert(is_line(query, at[n]) && line_at(query, at[n]) == *lines[n]);
        if defined(*lines[n]) is None {
            assert(is_test(query, at[n]));
        }
        lemma_line_covered(*lines[n]);
    }
    assert(steps_covered(marked, lines, sides, steps)) by {
        assert forall|k: int| 0 <= k < steps.len() implies covered(
            *sides[(#[trigger] steps[k]).side as int].other,
            0,
        ) && covered_truth(*lines[condition_of(sides, steps, k) as int], 0) by {
            assert(step_right(sides, steps.take(k), steps[k]));
            let side = sides[steps[k].side as int];
            assert(side_right(from, lines, side));
            assert(is_line(query, at[side.condition as int]));
            super::handing::lemma_side_defines(
                query,
                at[side.condition as int],
                side.name@,
                *side.other,
            );
            reveal(defined);
            assert(side.other.is is Field);
        }
    }
    assert(grows(marked, mid)) by {
        reveal(writes_told);
    }
    assert(proved_in(mid)) by {
        reveal(grows);
    }
    let m = Made {
        was: from,
        mid: marked,
        is: mid,
        l: is,
        lines,
        at,
        used,
        none,
        had,
        now: r,
        sides,
        steps,
        by,
        sorting,
    };
    assert forall|n: int| 0 <= n < lines.len() implies (#[trigger] sorting.places[n]) is Used
        || sorting.places[n] is Below by {
        if !(sorting.places[n] is Used) {
            assert(!used[n]);
            assert(is_test(query, at[n]));
            let path = compared(*lines[n])->Some_0;
            reveal(grows);
            lemma_same_variable(m, path.of@);
            lemma_reads_one(mid, *lines[n]);
        }
    }
    assert(finds_inputs(from, query));
    assert(one_each(from, query));
    assert(made_right(m, query));
}

/// A query without `match` asks for no zero value.
pub(super) proof fn lemma_no_match(ctx: Ctx)
    requires
        ctx.query.matched@.len() == 0,
    ensures
        no_zeros(ctx),
{
}

/// The rule of two events that share an address, one of them a login, is an ordinary query:
///
/// ```text
/// $e1.principal.ip = $ip
/// $e2.principal.ip = $ip
/// $e1.metadata.event_type = "USER_LOGIN"
/// ```
///
/// So what `Lowering::events` gives for it is what [`lemma_ordinary_rows`] asks of the lines, where
/// the two events are inputs and `$ip` is neither an input nor an outcome, which `Lowering::scan`
/// and the query make so.
pub(super) proof fn lemma_login_rule(
    l: Lowering,
    is: Lowering,
    query: Query,
    a: Path,
    b: Path,
    c: Path,
    ip: Text,
    r: Events,
)
    requires
        query.events@.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] query.events@[i]).says is Part,
        defined(line_at(query, 0)) == Some((ip, a)),
        defined(line_at(query, 1)) == Some((ip, b)),
        line_at(query, 2).is matches Kind::Compare(left, Sign::Eq, right, false) && left.is
            == Kind::Field(c) && plain_literal(*right) && right.is is Text,
        of_event(c),
        input_of(l, a.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, b.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, c.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, ip) is None,
        !l.outcomes.has(ip),
        proved_in(l),
        l.inputs@.len() > 0,
        l.placeholders.entries().len() == 0,
        are_sorted(l, is, query.events@, r),
    ensures
        plain_lines(query),
        ordinary_lines(query),
        exists|m: Made| #[trigger]
            made_right(m, query) && m.l == is && m.now == r && finds_inputs(m.was, query),
{
    super::stood::lemma_ordinary(l, query, a, b, line_at(query, 2), ip);
    assert(compared(line_at(query, 2)) == Some(c));
    assert forall|i: int| #[trigger] is_test(query, i) implies compared(line_at(query, i)) == Some(
        c,
    ) by {
        assert(i == 2);
    }
    assert(finds_inputs(l, query));
    lemma_events_made(l, is, query, r);
}

} // verus!
