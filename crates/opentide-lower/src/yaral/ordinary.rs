//! The rows of the joins of an ordinary query, from what the lowering made of its lines.
//!
//! What is proved ([`lemma_ordinary_rows`], and [`lemma_ordinary_windows`] with a tumbling or
//! hopping window in `match`): where each line of `events` assigns a placeholder from one field
//! (`$e.principal.ip = $ip`) or compares one field with a text, a number or a boolean by `=` or
//! `!=` ([`ordinary_lines`]), the rows of the joins are the members of the section. Nothing is asked any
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
//! A filter of a zero value of `match` is asked for by its own premise ([`zeros_right`]): it is
//! true where the placeholder is no zero value, and there is one for each that is asked for.
//! Nothing is asked where none is ([`lemma_no_zeros`]), as in a query without `match`
//! ([`lemma_no_match`]) or one with `allow_zero_values = true`.
//!
//! Premises, besides those of the theorems of `stood`: each row of an input fits what is asked of
//! its event ([`rows_fit`]), as `chained` asks of the rows of a join; the lowering reads each line
//! ([`lines_ready`]), which [`lemma_lines_ready`] gives where no variable assigns a placeholder
//! twice ([`assigned_once`]) and the paths are plain ones ([`paths_read`]); what the joins are
//! given is what the lowering wrote ([`fed_of`]); and [`zeros_right`], for `zero_tests` claims nothing where there is a
//! `match`.
//!
//! What `Lowering::events` gives of an ordinary query is what the theorems ask of it
//! ([`lemma_events_made`]), as for a rule of two events that share an address
//! ([`lemma_login_rule`]).
//!
//! Also the other lines about one event alone ([`super::lone`]): a comparison with a regular
//! expression, `in` a list or a column, a call of a function that the profile defines by a row, and
//! `and`, `or` and `not` of such. Of those, [`lemma_lines_ready`] gives that the lowering reads
//! `or` and `not` of comparisons with a literal ([`literal_tree`]), of one field or of several of one
//! event, not the others.
//!
//! Left out: a line that compares the fields of two events, or orders them; one that names a
//! placeholder and is no definition; and one that calls a function of no row, `group` or one of
//! `arrays.`.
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
use super::columns::reads_column;
use super::compare::single;
use super::expr::{
    covered, covered_plain, covered_truth, lemma_same_ready, lemma_same_test_ready, plain_literal,
    ready, test_ready,
};
use super::fed::{Fed, fed_right, feeds, input_right, names_right, own_of_feds, source_right};
use super::fields::keyed;
use super::fits::{
    fits, grows, input_of, lemma_fits_fewer, lemma_input_named, located, proved_in, unstripped,
};
use super::given::{Side, Step, says_side, side_right, step_right};
use super::handing::{
    columns_own, gives_of, lemma_columns_own, lemma_given_lines, lemma_given_own, lemma_has_lines,
    lemma_held_own, lemma_lands_all, lines_written, own_value,
};
use super::joins::{events_at, in_blocks, joined_as, pivot_of};
use super::kinds::of_stage;
use super::linked::{Chained, Said, all_told, given_to, held_of, mark, placed};
use super::marked::{
    Writing, column_on, condition_of, defined_by, names_in, steps_covered, test_on, writes_told,
};
use super::matched::matched;
use super::meaning::asked::Asked;
use super::meaning::fields::{field_value, path_type, seen};
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::{Copy, copies_of, groups_read, unnested};
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{
    Bound, Ctx, Held, Picks, asked_at, asked_of, excluded, joined, none_held, options, rows_of,
    source_of,
};
use super::meaning::stages::groups::{Span, keeps, nanos, spans_of};
use super::meaning::stages::reads::variables;
use super::meaning::{depth_limit, holds};
use super::members::{member_of, options_of, row_of_member};
use super::paired::{Link, spine, vars_of};
use super::partly::{about, given_there, handed_there, is_there, one_there};
use super::parts::{children, preorder};
use super::plans::only_filters;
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
    line_holds, lines_of, of_event, one_each, one_value, plain_lines, plain_query, says_line,
    sifts_so, sorts_query, type_by, zero_held,
};
use super::windowed::{any_row, clocked, feeds_paned, starts_some};
use super::{Ctx as Level, Lowering};
use crate::made::says_plan;
use crate::told::rows::within;
use crate::told::{true_when, worth};

verus! {

// ---- The lines of an ordinary query
/// The field of the one event that a line asks about, where it compares a field of it with a
/// literal or a regular expression by `=` or `!=`, is `in` or a call of a function of a row, or is
/// `and`, `or` or `not` of such ([`super::lone`]).
pub(super) open spec fn compared(part: Part) -> Option<Path> {
    super::lone::field_of(part)
}

/// The field that a line compares with a literal, which is no regular expression, by `=` or `!=`.
pub(super) open spec fn literal_compared(part: Part) -> Option<Path> {
    match part.is {
        Kind::Compare(a, sign, b, _) => match a.is {
            Kind::Field(path) if of_event(path) && plain_literal(*b) && !(b.is is Regex) && (
            sign is Eq || sign is Ne) => Some(path),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a line is such a comparison without `nocase`, or `and`, `or` or `not` of such, none
/// deeper than the lowering reads: the tests that [`lemma_lines_ready`] knows it to read.
pub(super) open spec fn literal_tree(part: Part, depth: nat) -> bool
    decreases part,
{
    &&& depth + 1 < depth_limit()
    &&& if part.is is And || part.is is Or || part.is is Not {
        forall|i: int|
            0 <= i < children(part).len() && is_smaller_than(children(part)[i], part)
                ==> literal_tree(#[trigger] children(part)[i], depth + 1)
    } else {
        literal_compared(part) is Some && (part.is matches Kind::Compare(_, _, _, nocase)
            && !nocase)
    }
}

/// Whether the field of each comparison with a literal in a line is read, each by its own path.
pub(super) open spec fn leaves_read(l: Lowering, i: int, q: Asked, part: Part) -> bool
    decreases part,
{
    if part.is is And || part.is is Or || part.is is Not {
        forall|k: int|
            0 <= k < children(part).len() && is_smaller_than(children(part)[k], part)
                ==> leaves_read(l, i, q, #[trigger] children(part)[k])
    } else {
        literal_compared(part) matches Some(path) ==> path_read(l, i, q, path)
    }
}

/// Whether each line assigns a placeholder from one field or asks about one event alone.
pub(super) open spec fn ordinary_lines(query: Query) -> bool {
    forall|i: int| #[trigger] is_test(query, i) ==> compared(line_at(query, i)) is Some
}

/// Whether each line that is no definition compares one field with a literal.
pub(super) open spec fn literal_lines(query: Query) -> bool {
    forall|i: int| #[trigger]
        is_test(query, i) ==> compared(line_at(query, i)) is Some && literal_tree(
            line_at(query, i),
            0,
        )
}

/// Such a line is one of the wider kind.
pub(super) proof fn lemma_literal_own(part: Part, path: Path)
    requires
        literal_compared(part) == Some(path),
    ensures
        compared(part) == Some(path),
{
    use super::parts::preorders_under;

    lemma_line_covered(part);
    if let Kind::Compare(a, _, b, _) = part.is {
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
        assert(preorder(part) =~= seq![part, *a, *b]);
        assert(super::lone::reads_only(*a, path.of@));
        assert(super::lone::reads_only(*b, path.of@));
        assert(super::lone::reads_only(part, path.of@));
        assert(preorder(part)[1].is == Kind::Field(path));
        assert(super::meaning::stages::reads::uses(*a, false).len() == 1);
        assert(super::lone::own_line(part, path));
        assert forall|other: Path| super::lone::own_line(part, other) implies other == path by {
            let k = choose|k: int|
                0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(
                    other,
                );
            assert(k == 1);
        }
    }
}

/// Whether `match` asks for no zero value of a placeholder.
pub(super) open spec fn no_zeros(ctx: Ctx) -> bool {
    forall|y: Text| !#[trigger] asks_zero(ctx, y)
}

/// What a line about one event says is of the event of its variable alone.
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
    hide(holds);
    assert(super::lone::own_line(part, path));
    super::lone::lemma_own_holds(ctx, p, h, r, g, part, path.of@, 0);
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
pub(super) proof fn lemma_own_held(ctx: Ctx, v: Text, b: Bound, cols: Seq<int>, n: int)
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
                    && own_held(ctx, v, b, cols, n).values[x] == own_value(ctx, v, b, cols[k])
                    && own_held(ctx, v, b, cols, n).typed.contains_key(x) && own_held(
                    ctx,
                    v,
                    b,
                    cols,
                    n,
                ).typed[x] == type_by(ctx, only(v, b), cols[k]),
    decreases n,
{
    if n > 0 {
        lemma_own_held(ctx, v, b, cols, n - 1);
        let less = own_held(ctx, v, b, cols, n - 1);
        let all = own_held(ctx, v, b, cols, n);
        let y = defined(line_at(ctx.query, cols[n - 1]))->Some_0.0;
        assert forall|x: Text| #[trigger] all.values.contains_key(x) implies exists|k: int|
            0 <= k < n && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == x
                && all.values[x] == own_value(ctx, v, b, cols[k]) && all.typed.contains_key(x)
                && all.typed[x] == type_by(ctx, only(v, b), cols[k]) by {
            if x == y {
                assert(all.values[x] == own_value(ctx, v, b, cols[n - 1]));
            } else {
                assert(less.values.contains_key(x));
                let k = choose|k: int|
                    0 <= k < n - 1 && defined(line_at(ctx.query, #[trigger] cols[k]))->Some_0.0 == x
                        && less.values[x] == own_value(ctx, v, b, cols[k])
                        && less.typed.contains_key(x) && less.typed[x] == type_by(
                        ctx,
                        only(v, b),
                        cols[k],
                    );
                assert(all.values[x] == own_value(ctx, v, b, cols[k]));
            }
        }
    }
}

// ---- What the lowering made of the lines
/// What `Lowering::definitions` and `Lowering::sort_lines` made of the lines: `was` is the
/// lowering before them, `mid` has the placeholders, `is` the columns and filters of
/// `definitions`, `l` those of the other lines; `none`, `had` and `now` are the lines there, and `last` has
/// the filters of the zero values of `match` too.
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
    pub last: Events<'p>,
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
    &&& m.at.no_duplicates()
    &&& is_bare(m.was, m.none)
    &&& defined_by(m.was, m.mid, m.is, m.lines, m.none, m.had, m.sides, m.steps, m.by)
    &&& m.by.said == query.condition@
    &&& proved_in(m.mid)
    &&& steps_covered(m.mid, m.lines, m.sides, m.steps)
    &&& sorts(m.lines, m.used, m.lines.len() as int, m.had, m.now, m.sorting)
    &&& sorted_told(m.is, m.l, m.lines, m.had, m.now, m.sorting)
    &&& reads_right(m.is, m.lines, m.had, m.now, m.sorting)
    &&& forall|n: int|
        0 <= n < m.lines.len() ==> (#[trigger] m.sorting.places[n]) is Used
            || m.sorting.places[n] is Below
    &&& only_filters(m.now, m.last)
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
    &&& f.tests == m.last.filters@[i]@
    &&& forall|b: Bound| #[trigger]
        (f.reads.values)(b) == cols.map_values(|e: int| own_value(ctx, v, b, e))
    &&& forall|g: int, b: Bound|
        0 <= g < m.now.filters@[i]@.len() ==> #[trigger] (f.hold)(g, b) == holds(
            own_ask(ctx, v, b, cols, cols.len() as int),
            line_at(ctx.query, filter_line(m, i, g)),
            0,
        )
}

/// Whether the filters of the zero values of `match` say what they should: `zeros` is the
/// placeholder of each. Each is true on a row of its input where it holds of the event, which is
/// where what the placeholder holds for a choice of events is no zero value; and there is one for
/// each that `match` asks for.
pub(super) open spec fn zeros_right(
    m: Made,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
) -> bool {
    &&& forall|a: int, g: int|
        #![trigger zeros(a, g)]
        0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g < feds[a].tests.len()
            ==> asks_zero(ctx, zeros(a, g)) && assigns(ctx.query, zeros(a, g)) && zero_told(
            ctx,
            vars[a],
            feds[a],
            g,
            zeros(a, g),
        )
    &&& forall|y: Text| #[trigger]
        asks_zero(ctx, y) && assigns(ctx.query, y) ==> exists|a: int, g: int|
            0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g
                < feds[a].tests.len() && #[trigger] zeros(a, g) == y
}

/// The same of one of them.
pub(super) open spec fn zero_told(ctx: Ctx, v: Text, f: Fed, g: int, y: Text) -> bool {
    &&& forall|t: Tuple, b: Bound| #[trigger]
        row_is(f.reads, t, b) ==> true_when(
            f.reads.world,
            f.tests[g],
            Scope { row: t.row, ..f.reads.at },
            (f.hold)(g, b),
        )
    &&& forall|p: Picks| #[trigger]
        all_given(ctx, p) && p.contains_key(v) && is_choice(ctx, p) && one_value(ctx, p, y) ==> (
        f.hold)(g, p[v]) == !zero_held(member_of(ctx, p).held, y)
}

/// Whether each variable that has something in `p` has one of its source's events and copies.
pub(super) open spec fn is_choice(ctx: Ctx, p: Picks) -> bool {
    forall|v: Text| #[trigger] p.dom().contains(v) ==> options_of(ctx, any_row())(v).contains(p[v])
}

/// What lists have together is what one of them has.
pub(super) proof fn lemma_in_flat<T>(lists: Seq<Seq<T>>, x: T)
    ensures
        lists.flatten().contains(x) <==> exists|n: int|
            0 <= n < lists.len() && (#[trigger] lists[n]).contains(x),
    decreases lists.len(),
{
    if lists.len() > 0 {
        let rest = lists.drop_first();
        lemma_in_flat(rest, x);
        let (a, b) = (lists.first(), rest.flatten());
        assert(lists.flatten() == a + b);
        if a.contains(x) {
            let i = a.index_of(x);
            assert((a + b)[i] == x);
            assert(lists[0].contains(x));
        }
        if b.contains(x) {
            let i = b.index_of(x);
            assert((a + b)[a.len() + i] == x);
            let n = choose|n: int| 0 <= n < rest.len() && (#[trigger] rest[n]).contains(x);
            assert(lists[n + 1] == rest[n]);
        }
        if (a + b).contains(x) {
            let i = (a + b).index_of(x);
            if i < a.len() {
                assert(a[i] == x);
            } else {
                assert(b[i - a.len()] == x);
            }
        }
        if exists|n: int| 0 <= n < lists.len() && (#[trigger] lists[n]).contains(x) {
            let n = choose|n: int| 0 <= n < lists.len() && (#[trigger] lists[n]).contains(x);
            if n > 0 {
                assert(rest[n - 1] == lists[n]);
            }
        }
    }
}

/// An event and copy that is one of those that are kept is one of all.
pub(super) proof fn lemma_options_wider(
    ctx: Ctx,
    v: Text,
    keep: spec_fn(Text, Source) -> bool,
    b: Bound,
)
    requires
        options_of(ctx, keep)(v).contains(b),
    ensures
        options_of(ctx, any_row())(v).contains(b),
{
    let rows = rows_of(ctx, v);
    let of = |kept: spec_fn(Text, Source) -> bool|
        Seq::new(
            rows.len(),
            |i: int|
                if kept(v, rows[i]) {
                    copies_of(source_of(ctx, v), rows[i].record, unnested(ctx.query, v)).filter(
                        |c: Copy| !excluded(ctx, v, rows[i].record, c),
                    ).map_values(|c: Copy| Bound { row: i as nat, copy: c })
                } else {
                    Seq::empty()
                },
        );
    let (some, all) = (of(keep), of(any_row()));
    assert(options(ctx, v, keep) =~= some.flatten());
    assert(options(ctx, v, any_row()) =~= all.flatten());
    lemma_in_flat(some, b);
    lemma_in_flat(all, b);
    let n = choose|n: int| 0 <= n < some.len() && (#[trigger] some[n]).contains(b);
    assert(any_row()(v, rows[n]));
    assert(all[n] == some[n]);
}

/// So each way to give every variable one of them is a choice.
pub(super) proof fn lemma_picked_choice(
    ctx: Ctx,
    vars: Seq<Text>,
    keep: spec_fn(Text, Source) -> bool,
    k: int,
)
    requires
        0 <= k < all_picks(vars, options_of(ctx, keep)).len(),
    ensures
        is_choice(ctx, all_picks(vars, options_of(ctx, keep))[k]),
{
    let of = options_of(ctx, keep);
    let q = all_picks(vars, of)[k];
    lemma_picks_named(vars, of, k);
    assert forall|v: Text| #[trigger] q.dom().contains(v) implies options_of(ctx, any_row())(
        v,
    ).contains(q[v]) by {
        assert(vars.to_set().contains(v));
        assert(vars.contains(v));
        lemma_options_wider(ctx, v, keep, q[v]);
    }
}

/// Where no zero value is asked for, nothing is to be said of them.
pub(super) proof fn lemma_no_zeros(
    m: Made,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
)
    requires
        no_zeros(ctx),
        m.last == m.now,
        feds.len() == chain.len(),
        forall|a: int|
            0 <= a < chain.len() ==> (#[trigger] feds[a]).tests
                == m.last.filters@[chain[a].0 as int]@,
    ensures
        zeros_right(m, ctx, chain, vars, feds, zeros),
{
    assert forall|a: int, g: int|
        #![trigger zeros(a, g)]
        0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g
            < feds[a].tests.len() implies false by {
        assert(feds[a].tests == m.last.filters@[chain[a].0 as int]@);
    }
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

/// Whether the lowering can read the lines of the columns and filters of an input, asked of each
/// event and copy that it has a row of.
pub(super) open spec fn lines_ready(m: Made, ctx: Ctx, i: int, r: Reads) -> bool {
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    &&& forall|t: Tuple, b: Bound, k: int, n: int, x: Text, other: Part|
        #![trigger bare_row(r, t, b), own_ask(ctx, v, b, cols, n), says_side(line_at(ctx.query, cols[k]), x, other)]
        bare_row(r, t, b) && 0 <= k < cols.len() && 0 <= n <= k && says_side(
            line_at(ctx.query, cols[k]),
            x,
            other,
        ) ==> ready(m.l, Level::Below(i as usize), own_ask(ctx, v, b, cols, n), other, 0)
    &&& forall|t: Tuple, b: Bound, g: int| #[trigger]
        bare_row(r, t, b) && 0 <= g < m.now.filters@[i]@.len() ==> #[trigger] test_ready(
            m.l,
            Level::Below(i as usize),
            own_ask(ctx, v, b, cols, cols.len() as int),
            line_at(ctx.query, filter_line(m, i, g)),
            0,
        )
}

/// A line that gives an input a placeholder, or is a filter of one: of a field of its variable.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_step_line(m: Made, query: Query, k: int)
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
        lines_ready(m, ctx, i, f.reads),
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
        lines_ready(m, ctx, i, f.reads),
        forall|t: Tuple, b: Bound, g: int|
            #![trigger row_is(f.reads, t, b), f.tests[g]]
            row_is(f.reads, t, b) && m.now.filters@[i]@.len() <= g < f.tests.len() ==> true_when(
                f.reads.world,
                f.tests[g],
                Scope { row: t.row, ..f.reads.at },
                (f.hold)(g, b),
            ),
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
        row_is(r, t, b) && 0 <= g < f.tests.len() implies true_when(
        r.world,
        f.tests[g],
        Scope { row: t.row, ..r.at },
        (f.hold)(g, b),
    ) by {
        if g < m.now.filters@[i]@.len() {
            assert(m.last.filters@[i]@[g] == m.now.filters@[i]@[g]);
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
    assert(super::lone::own_line(part, path));
    let k = choose|k: int|
        0 <= k < preorder(part).len() && (#[trigger] preorder(part)[k]).is == Kind::Field(path);
    assert(super::given::reads_input(m.is, preorder(part)[k], n));
    assert(super::given::some_reads(m.is, preorder(part), n));
    assert(on == seq![n]);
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
pub(super) open spec fn lines_from(
    m: Made,
    l: Lowering,
    chain: Chained,
    zeros: spec_fn(int, int) -> Text,
) -> Lines {
    Lines {
        filters: |a: int, g: int|
            if g < m.by.filters[chain[a].0 as int].len() {
                Sifts::Again(filter_line(m, chain[a].0 as int, g))
            } else if g < m.now.filters@[chain[a].0 as int]@.len() {
                Sifts::Line(filter_line(m, chain[a].0 as int, g))
            } else {
                Sifts::Zero(zeros(a, g))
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
pub(super) proof fn lemma_col_named(m: Made, ctx: Ctx, i: int, f: Fed, k: int)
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
    zeros: spec_fn(int, int) -> Text,
    p: Picks,
    a: int,
    g: int,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        joins_all(m, ctx, l, chain, vars, feds),
        given_there(ctx, p),
        0 <= a < chain.len(),
        p.contains_key(vars[a]),
        0 <= g < m.by.filters[chain[a].0 as int].len(),
        super::handing::given_lines(
            l,
            ctx.query,
            chain,
            feds,
            lines_from(m, l, chain, zeros),
            m.by,
        ),
        columns_own(
            l,
            ctx,
            chain,
            lines_from(m, l, chain, zeros),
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
            lines_from(m, l, chain, zeros),
            p,
            a,
            (lines_from(m, l, chain, zeros).filters)(a, g),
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
    let of = lines_from(m, l, chain, zeros);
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
    assert(is_there(ctx.query, p, cols[h]));
    lemma_given_own(ctx, p, v, cols[h]);
    assert(!(one(held.values[x]) is Missing));
    lemma_again(ctx, only(v, b), held, j, x);
    lemma_given_own(ctx, p, v, j);
    assert(own_value(ctx, v, b, j) == given_by(ctx, only(v, b), j));
    assert(g < m.now.filters@[i]@.len()) by {
        reveal(defined_by);
        reveal(sorts);
        lemma_same_sizes(m);
        lemma_sorted_sizes(m);
        assert(m.had.filters@[i]@.len() == wrote.len());
        assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
    }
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
    zeros: spec_fn(int, int) -> Text,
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
        m.by.filters[chain[a].0 as int].len() <= g < m.now.filters@[chain[a].0 as int]@.len(),
    ensures
        sifts_so(
            l,
            ctx,
            chain,
            lines_from(m, l, chain, zeros),
            p,
            a,
            (lines_from(m, l, chain, zeros).filters)(a, g),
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
    zeros: spec_fn(int, int) -> Text,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
    ensures
        super::handing::given_lines(
            l,
            ctx.query,
            chain,
            feds,
            lines_from(m, l, chain, zeros),
            m.by,
        ),
        has_lines(l, m.last, ctx, chain, feds, lines_from(m, l, chain, zeros)),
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
    let of = lines_from(m, l, chain, zeros);
    let query = ctx.query;
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    lemma_gives(m, ctx, l, chain, vars, feds, zeros);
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
            assert(m.now.filters@[i]@.is_prefix_of(m.last.filters@[i]@));
            assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len()
                + m.sorting.filters[i].len());
        }
    }
    assert forall|y: Text| #[trigger]
        asks_zero(ctx, y) && assigns(ctx.query, y) implies super::stood::sifted_by(
        feds,
        of,
        Sifts::Zero(y),
    ) by {
        let (a, g) = choose|a: int, g: int|
            0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g
                < feds[a].tests.len() && #[trigger] zeros(a, g) == y;
        let i = chain[a].0 as int;
        assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
        assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
        assert((of.filters)(a, g) == Sifts::Zero(y));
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
    assert(has_lines(l, m.last, ctx, chain, feds, of)) by {
        reveal(has_lines);
        assert(m.last.pairs == m.now.pairs);
    }
}

/// The filters of an input are those of `definitions` and then the sorted lines.
pub(super) proof fn lemma_sorted_sizes(m: Made)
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
        m.now.filters@.len() == m.was.inputs@.len(),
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
    zeros: spec_fn(int, int) -> Text,
    a: int,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
        0 <= a < chain.len(),
    ensures
        columns_own(
            l,
            ctx,
            chain,
            lines_from(m, l, chain, zeros),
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
    let of = lines_from(m, l, chain, zeros);
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    let i = chain[a].0 as int;
    assert(m.none.bound@[i]@.len() == 0);
    assert(fed_of(m, ctx, i, feds[a]));
    assert(gives_of(of, l, chain, feds, m.sides, m.steps, m.by, m.at)) by {
        lemma_gives(m, ctx, l, chain, vars, feds, zeros);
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
    zeros: spec_fn(int, int) -> Text,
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
        m.now.filters@.len() == m.was.inputs@.len(),
        only_filters(m.now, m.last),
    ensures
        gives_of(lines_from(m, l, chain, zeros), l, chain, feds, m.sides, m.steps, m.by, m.at),
{
    hide(placed);
    hide(holds);
    let of = lines_from(m, l, chain, zeros);
    assert forall|a: int, g: int|
        0 <= a < chain.len() && 0 <= g < m.by.filters[chain[a].0 as int].len() implies g
        < feds[a].tests.len() && #[trigger] (of.filters)(a, g) == Sifts::Again(
        m.at[condition_of(m.sides, m.steps, m.by.filters[chain[a].0 as int][g]) as int],
    ) by {
        let i = chain[a].0 as int;
        assert(fed_of(m, ctx, i, feds[a]));
        assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
        assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
        assert(m.now.filters@[i]@.is_prefix_of(m.last.filters@[i]@));
    }
}

/// A filter of a zero value says so of the choice.
proof fn lemma_zero_says(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    p: Picks,
    a: int,
    g: int,
)
    requires
        zeros_right(m, ctx, chain, vars, feds, zeros),
        all_given(ctx, p),
        is_choice(ctx, p),
        0 <= a < chain.len(),
        p.contains_key(vars[a]),
        m.by.filters[chain[a].0 as int].len() <= m.now.filters@[chain[a].0 as int]@.len() <= g
            < feds[a].tests.len(),
    ensures
        sifts_so(
            l,
            ctx,
            chain,
            lines_from(m, l, chain, zeros),
            p,
            a,
            (lines_from(m, l, chain, zeros).filters)(a, g),
            (feds[a].hold)(g, p[vars[a]]),
        ),
{
    hide(asks_zero);
    hide(assigns);
    hide(all_given);
    hide(one_value);
    hide(zero_held);
    hide(member_of);
    let y = zeros(a, g);
    assert(zero_told(ctx, vars[a], feds[a], g, y));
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
    zeros: spec_fn(int, int) -> Text,
    x: Said,
    p: Picks,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
        x.held == held_of(l, feds),
        all_given(ctx, p),
        is_choice(ctx, p),
        forall|a: int| 0 <= a < vars.len() ==> p.contains_key(#[trigger] vars[a]),
    ensures
        handed(l, m.last, ctx, chain, vars, feds, x, lines_from(m, l, chain, zeros), p),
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
    hide(columns_own);
    hide(defines);
    hide(zeros_right);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    let of = lines_from(m, l, chain, zeros);
    let query = ctx.query;
    let names = l.placeholders.entries();
    lemma_handed_has(m, ctx, l, chain, vars, feds, zeros);
    assert(m.last.pairs@.len() == 0) by {
        reveal(made_right);
        lemma_no_others(m);
    }
    assert forall|a: int| 0 <= a < chain.len() implies m.by.filters[(
    #[trigger] chain[a]).0 as int].len() <= m.now.filters@[chain[a].0 as int]@.len() by {
        reveal(made_right);
        lemma_same_sizes(m);
        lemma_sorted_sizes(m);
        let i = chain[a].0 as int;
        assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
        assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
    }
    assert(given_there(ctx, p)) by {
        reveal(all_given);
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
        lemma_handed_columns(m, ctx, l, chain, vars, feds, zeros, a);
        if k < m.by.filters[chain[a].0 as int].len() {
            lemma_again_says(m, ctx, l, chain, vars, feds, zeros, p, a, k);
        } else if k < m.now.filters@[chain[a].0 as int]@.len() {
            lemma_line_says(m, ctx, l, chain, vars, feds, zeros, p, a, k);
        } else {
            lemma_zero_says(m, ctx, l, chain, vars, feds, zeros, p, a, k);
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
        lemma_handed_columns(m, ctx, l, chain, vars, feds, zeros, a);
        lemma_held_own(l, ctx, chain, vars, feds, of, p, cols_of(m, chain[a].0 as int), n, a);
    }
}

/// The inputs are as many before and after `definitions`, each with its lists.
pub(super) proof fn lemma_same_sizes(m: Made)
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

/// So no line is a key of the joins, by all that the lines made.
pub(super) proof fn lemma_no_pairs(m: Made, query: Query)
    requires
        made_right(m, query),
    ensures
        m.last.pairs@.len() == 0,
{
    lemma_no_others(m);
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
            &&& lines_ready(m, ctx, i, f.reads)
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
    zeros: spec_fn(int, int) -> Text,
    j: formal::Json,
    p: means::Plan,
    at: Scope,
)
    requires
        may_lack(ctx.query) == Set::<Text>::empty(),
        groups_read(ctx.query).len() == 0,
        plain_query(ctx),
        ordinary_lines(ctx.query),
        zeros_right(m, ctx, chain, vars_of(links), feds, zeros),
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
        joined_as(l, m.last, None, chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        x.held == held_of(l, feds),
        all_told(l, m.last, None, chain, vars_of(links), w, s, own_of_feds(feds), x),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own_of_feds(feds)),
        ),
{
    let vars = vars_of(links);
    let of = lines_from(m, l, chain, zeros);
    lemma_all_fed(m, ctx, keep, l, chain, vars, feds, zeros);
    lemma_all_handed(m, ctx, keep, l, chain, vars, feds, zeros, x);
    lemma_linked_lines(l, m.last, chain, w, s, x, of, ctx, keep, links, feds, j, p, at);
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
    zeros: spec_fn(int, int) -> Text,
)
    requires
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        inputs_right(m, ctx, keep, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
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
        lemma_one_fed(m, ctx, keep, l, chain, vars, feds, zeros, a);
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
    zeros: spec_fn(int, int) -> Text,
    a: int,
)
    requires
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        made_right(m, ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        inputs_right(m, ctx, keep, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
        0 <= a < feds.len(),
    ensures
        fed_right(ctx, keep, vars[a], feds[a]),
{
    hide(made_right);
    hide(row_is);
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
    assert forall|t: Tuple, b: Bound, g: int|
        #![trigger row_is(f.reads, t, b), f.tests[g]]
        row_is(f.reads, t, b) && m.now.filters@[i]@.len() <= g < f.tests.len() implies true_when(
        f.reads.world,
        f.tests[g],
        Scope { row: t.row, ..f.reads.at },
        (f.hold)(g, b),
    ) by {
        assert(zero_told(ctx, vars[a], f, g, zeros(a, g)));
    }
    lemma_filters_told(m, ctx, i, f);
}

/// The lines were handed on for each choice of events.
#[verifier::rlimit(80)]
pub(super) proof fn lemma_all_handed(
    m: Made,
    ctx: Ctx,
    keep: spec_fn(Text, Source) -> bool,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    x: Said,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
        x.held == held_of(l, feds),
        forall|q: Picks| #[trigger]
            all_picks(vars, options_of(ctx, keep)).contains(q) ==> all_given(ctx, q),
    ensures
        handed_all(l, m.last, ctx, keep, chain, vars, feds, x, lines_from(m, l, chain, zeros)),
{
    hide(made_right);
    hide(joins_all);
    hide(all_given);
    hide(handed);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(zeros_right);
    hide(held_of);
    hide(all_picks);
    hide(lines_from);
    hide(is_choice);
    let every = all_picks(vars, options_of(ctx, keep));
    let of = lines_from(m, l, chain, zeros);
    assert forall|q: Picks| #[trigger] every.contains(q) implies all_given(ctx, q) && handed(
        l,
        m.last,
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
        lemma_picked_choice(ctx, vars, keep, k);
        lemma_handed(m, ctx, l, chain, vars, feds, zeros, x, q);
    }
}

// ---- Where some events may be absent
/// Whether the filters of the zero values of `match` say what they should of events of which some
/// may be absent: each stands on one of the first `n` inputs, which have to be there, by a
/// placeholder that a line gives it, and holds where the placeholder has no zero value.
pub(super) open spec fn zeros_there(
    m: Made,
    ctx: Ctx,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    n: int,
) -> bool {
    forall|a: int, g: int|
        #![trigger zeros(a, g)]
        0 <= a < chain.len() && m.now.filters@[chain[a].0 as int]@.len() <= g < feds[a].tests.len()
            ==> {
            let y = zeros(a, g);
            &&& a < n
            &&& exists|i: int| #[trigger] defines(ctx.query, i, y) && about(ctx.query, i) == vars[a]
            &&& forall|p: Picks| #[trigger]
                given_there(ctx, p) && p.contains_key(vars[a]) && one_there(ctx, p, y) ==> (
                feds[a].hold)(g, p[vars[a]]) == !zero_held(member_of(ctx, p).held, y)
        }
}

/// The lines were handed on to the inputs of the events that are there, whichever are: the
/// premise `partly::handed_there`, from what the lowering made of them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_handed_there(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    zeros: spec_fn(int, int) -> Text,
    n: int,
    x: Said,
    p: Picks,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        joins_all(m, ctx, l, chain, vars, feds),
        zeros_right(m, ctx, chain, vars, feds, zeros),
        zeros_there(m, ctx, chain, vars, feds, zeros, n),
        x.held == held_of(l, feds),
        given_there(ctx, p),
        n <= vars.len(),
        forall|a: int| 0 <= a < n ==> p.contains_key(#[trigger] vars[a]),
    ensures
        m.last.pairs@.len() == 0,
        has_lines(l, m.last, ctx, chain, feds, lines_from(m, l, chain, zeros)),
        handed_there(l, ctx, chain, vars, feds, x, lines_from(m, l, chain, zeros), p),
{
    hide(holds);
    hide(defined);
    hide(compared);
    hide(given_by);
    hide(sifts_so);
    hide(has_lines);
    hide(made_right);
    hide(placed);
    hide(columns_own);
    hide(zeros_right);
    hide(plain_query);
    hide(ordinary_lines);
    hide(finds_inputs);
    hide(given_there);
    hide(one_there);
    hide(zero_held);
    hide(asks_zero);
    hide(member_of);
    let of = lines_from(m, l, chain, zeros);
    let query = ctx.query;
    let names = l.placeholders.entries();
    lemma_handed_has(m, ctx, l, chain, vars, feds, zeros);
    assert(m.last.pairs@.len() == 0) by {
        reveal(made_right);
        lemma_no_others(m);
    }
    assert forall|a: int, k: int|
        #![trigger (of.filters)(a, k)]
        0 <= a < chain.len() && 0 <= k < feds[a].tests.len() implies match (of.filters)(a, k) {
        Sifts::Line(i) | Sifts::Again(i) => about(query, i) == vars[a] && (p.contains_key(vars[a])
            ==> sifts_so(
            l,
            ctx,
            chain,
            of,
            p,
            a,
            (of.filters)(a, k),
            (feds[a].hold)(k, p[vars[a]]),
        )),
        Sifts::Zero(y) => asks_zero(ctx, y) && p.contains_key(vars[a]) && (one_there(ctx, p, y)
            ==> (feds[a].hold)(k, p[vars[a]]) == !zero_held(member_of(ctx, p).held, y)) && exists|
            i: int,
        |
            is_there(query, p, i) && #[trigger] defines(query, i, y),
    } by {
        let i = chain[a].0 as int;
        lemma_filter_about(m, ctx, l, chain, vars, feds, i, k);
        if k < m.by.filters[i].len() {
            if p.contains_key(vars[a]) {
                lemma_handed_columns(m, ctx, l, chain, vars, feds, zeros, a);
                lemma_again_says(m, ctx, l, chain, vars, feds, zeros, p, a, k);
            }
        } else if k < m.now.filters@[i]@.len() {
            if p.contains_key(vars[a]) {
                lemma_line_says(m, ctx, l, chain, vars, feds, zeros, p, a, k);
            }
        } else {
            let y = zeros(a, k);
            assert(asks_zero(ctx, y)) by {
                reveal(zeros_right);
            }
            let e = choose|e: int| #[trigger] defines(query, e, y) && about(query, e) == vars[a];
            assert(is_there(query, p, e));
        }
    }
    assert forall|e: int, a: int|
        0 <= e < names.len() && 0 <= a < chain.len() && #[trigger] given_to(
            l,
            chain,
            e,
            a,
        ) implies defines(query, (of.gives)(e, a), names[e].0@) && about(query, (of.gives)(e, a))
        == vars[a] && (p.contains_key(vars[a]) ==> (x.held)(e, a, p[vars[a]]) == given_by(
        ctx,
        p,
        (of.gives)(e, a),
    )) by {
        let (f, cols) = (feds[a], cols_of(m, chain[a].0 as int));
        assert(placed(l, chain, a, f));
        lemma_handed_columns(m, ctx, l, chain, vars, feds, zeros, a);
        assert(about(query, (of.gives)(e, a)) == vars[a]) by {
            reveal(placed);
            reveal(columns_own);
            let k = choose|k: int|
                0 <= k < f.names.len() && (#[trigger] f.names[k])@ == #[trigger] mark(l, e);
            assert(f.reads.bound[k].0@ == mark(l, e));
            assert((of.gives)(e, a) == cols[k]);
        }
        if p.contains_key(vars[a]) {
            lemma_held_own(l, ctx, chain, vars, feds, of, p, cols, e, a);
        }
    }
}

/// A filter of an input that is of a line is of one about its variable.
#[verifier::spinoff_prover]
proof fn lemma_filter_about(
    m: Made,
    ctx: Ctx,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    i: int,
    g: int,
)
    requires
        made_right(m, ctx.query),
        plain_query(ctx),
        ordinary_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        0 <= i < m.was.inputs@.len(),
        0 <= g,
    ensures
        m.by.filters[i].len() <= m.now.filters@[i]@.len(),
        g < m.now.filters@[i]@.len() ==> about(ctx.query, filter_line(m, i, g)) == var_of(m, i),
{
    hide(holds);
    hide(compared);
    hide(sorted_told);
    hide(reads_right);
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    assert(m.had.filters@[i]@.len() == m.by.filters[i].len());
    assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + m.sorting.filters[i].len());
    if g < m.by.filters[i].len() {
        let wrote = m.by.filters[i];
        assert(just_those(wrote, m.steps.len() as int, test_on(m.steps, i)));
        assert(test_on(m.steps, i)(wrote[g]));
        lemma_step_line(m, ctx.query, wrote[g]);
    } else if g < m.now.filters@[i]@.len() {
        let sorted = m.sorting.filters[i];
        let h = g - m.by.filters[i].len();
        assert(just_those(sorted, m.lines.len() as int, filters_on(m.sorting.places, i)));
        assert(filters_on(m.sorting.places, i)(sorted[h]));
        lemma_below(m, ctx.query, i, sorted[h]);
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
    zeros: spec_fn(int, int) -> Text,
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
        zeros_right(m, ctx, chain, vars_of(links), feds, zeros),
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
        joined_as(l, m.last, Some(window), chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        x.held == held_of(l, feds),
        all_told(l, m.last, Some(window), chain, vars_of(links), w, s, all_panes(feds, panes), x),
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
    let of = lines_from(m, l, chain, zeros);
    lemma_all_fed(m, ctx, any_row(), l, chain, vars, feds, zeros);
    lemma_all_handed(m, ctx, keep, l, chain, vars, feds, zeros, x);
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
        m.last,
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

// ---- What the lowering reads
/// Whether the lowering reads a path of an input's event: the path is known, of a column that the
/// input has, no stage's, with no key in it, and it has one value and no record.
pub(super) open spec fn path_read(l: Lowering, i: int, q: Asked, path: Path) -> bool {
    &&& of_event(path)
    &&& reads_column(l, path, false, Level::Below(i as usize), q)
    &&& located(l, path) is Some
    &&& !of_stage(l, path)
    &&& unstripped(l, path)
    &&& !keyed(path.steps@)
    &&& single(field_value(q, path))
}

/// Whether the lines about an input are of such paths, and no search's setting leaves the letters
/// of a word open.
pub(super) open spec fn paths_read(m: Made, ctx: Ctx, i: int, r: Reads) -> bool {
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    &&& !m.l.search
    &&& forall|t: Tuple, b: Bound, n: int, e: int|
        #![trigger bare_row(r, t, b), own_ask(ctx, v, b, cols, n), line_at(ctx.query, e)]
        bare_row(r, t, b) && 0 <= n <= cols.len() && is_line(ctx.query, e) ==> match defined(
            line_at(ctx.query, e),
        ) {
            Some((_, path)) => path.of@ == v ==> path_read(
                m.l,
                i,
                own_ask(ctx, v, b, cols, n),
                path,
            ),
            None => compared(line_at(ctx.query, e)) matches Some(path) && (path.of@ == v
                ==> path_read(m.l, i, own_ask(ctx, v, b, cols, n), path) && leaves_read(
                m.l,
                i,
                own_ask(ctx, v, b, cols, n),
                line_at(ctx.query, e),
            )),
        }
}

/// A field that is read is ready.
proof fn lemma_path_ready(l: Lowering, i: int, q: Asked, part: Part, path: Path, depth: nat)
    requires
        part.is == Kind::Field(path),
        path_read(l, i, q, path),
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        !q.grouped,
        depth < depth_limit(),
    ensures
        ready(l, Level::Below(i as usize), q, part, depth),
{
}

/// A literal is ready.
proof fn lemma_literal_ready(l: Lowering, here: Level, q: Asked, part: Part, depth: nat)
    requires
        plain_literal(part),
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        depth < depth_limit(),
    ensures
        ready(l, here, q, part, depth),
{
    hide(super::boxes::readable);
    hide(super::funcs::call_ready);
    hide(super::listed::array_ready);
    assert(super::parts::children(part) =~= Seq::empty());
    assert(super::listed::array_ready(l, here, q, part, depth)) by {
        reveal(super::listed::array_ready);
    }
    assert(super::funcs::call_ready(l, here, q, part, depth)) by {
        reveal(super::funcs::call_ready);
    }
}

/// A literal has one value.
proof fn lemma_literal_single(q: Asked, part: Part, depth: nat)
    requires
        plain_literal(part),
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        depth < depth_limit(),
    ensures
        single(super::meaning::value_in(q, part, depth, None)),
{
    use super::meaning::{leaf, value_in};

    assert(value_in(q, part, depth, None) == leaf(q, part, depth, None));
    let v = leaf(q, part, depth, None);
    assert(!(v is List) && !(v is Map));
    assert(one(v) == v);
}

/// The lowering knows such a field as the meaning does, and the literal too.
proof fn lemma_known(l: Lowering, i: int, q: Asked, a: Part, b: Part, path: Path)
    requires
        a.is == Kind::Field(path),
        path_read(l, i, q, path),
        plain_literal(b),
        !(b.is is Regex),
    ensures
        super::compare::known_alike(l, q, a),
        super::compare::known_alike(l, q, b),
{
    hide(super::meaning::typing);
    hide(reads_column);
    hide(field_value);
    hide(located);
    hide(unstripped);
    hide(single);
    reveal_with_fuel(super::kinds::source_of, 2);
}

/// The lowering knows both sides of such a comparison as the meaning does.
#[verifier::spinoff_prover]
proof fn lemma_sides_known(l: Lowering, i: int, q: Asked, part: Part, path: Path, depth: nat)
    requires
        literal_compared(part) == Some(path),
        path_read(l, i, q, path),
        part.is matches Kind::Compare(_, _, _, nocase) && !nocase,
        !l.search,
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        q.fields == Map::<_, Value>::empty(),
        !q.grouped,
        depth + 1 < depth_limit(),
    ensures
        super::compare::sides_ready(l, Level::Below(i as usize), q, part, depth),
{
    hide(super::boxes::readable);
    hide(super::meaning::typing);
    hide(super::meaning::value_in);
    hide(super::compare::known_alike);
    hide(super::compare::unlettered);
    hide(super::patterns::pattern_ready);
    hide(super::exists::counts_rows);
    hide(plain_literal);
    hide(single);
    hide(path_read);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        assert(of_event(path) && single(field_value(q, path))) by {
            reveal(path_read);
        }
        lemma_field_worth(q, *a, path, depth + 1);
        lemma_literal_single(q, *b, depth + 1);
        lemma_known(l, i, q, *a, *b, path);
    }
}

/// A comparison of such a field with a literal is ready.
#[verifier::spinoff_prover]
proof fn lemma_compared_ready(l: Lowering, i: int, q: Asked, part: Part, path: Path, depth: nat)
    requires
        literal_compared(part) == Some(path),
        path_read(l, i, q, path),
        part.is matches Kind::Compare(_, _, _, nocase) && !nocase,
        !l.search,
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        q.fields == Map::<_, Value>::empty(),
        !q.grouped,
        depth + 1 < depth_limit(),
    ensures
        test_ready(l, Level::Below(i as usize), q, part, depth),
{
    hide(super::boxes::readable);
    hide(super::compare::sides_ready);
    hide(super::funcs::call_ready);
    hide(super::listed::array_ready);
    hide(path_read);
    let here = Level::Below(i as usize);
    if let Kind::Compare(a, sign, b, nocase) = part.is {
        lemma_path_ready(l, i, q, *a, path, depth + 1);
        lemma_literal_ready(l, here, q, *b, depth + 1);
        lemma_sides_known(l, i, q, part, path, depth);
        let under = children(part);
        assert(under =~= seq![*a, *b]);
        assert(super::listed::array_ready(l, here, q, part, depth)) by {
            reveal(super::listed::array_ready);
        }
        assert(super::funcs::call_ready(l, here, q, part, depth)) by {
            reveal(super::funcs::call_ready);
        }
        assert forall|k: int| 0 <= k < under.len() implies test_ready(
            l,
            here,
            q,
            under[k],
            depth + 1,
        ) && ready(l, here, q, #[trigger] under[k], depth + 1) by {
            if k == 0 {
                assert(under[k] == *a);
            } else {
                assert(under[k] == *b);
            }
        }
        reveal_with_fuel(ready, 1);
    }
}

/// So is a test of them.
proof fn lemma_tree_ready(l: Lowering, i: int, q: Asked, part: Part, depth: nat)
    requires
        literal_tree(part, depth),
        leaves_read(l, i, q, part),
        !l.search,
        q.totals == Map::<opentide_core::ByteSpan, Value>::empty(),
        q.fields == Map::<_, Value>::empty(),
        !q.grouped,
    ensures
        test_ready(l, Level::Below(i as usize), q, part, depth),
    decreases part,
{
    if part.is is And || part.is is Or || part.is is Not {
        let here = Level::Below(i as usize);
        assert forall|k: int|
            0 <= k < children(part).len() && is_smaller_than(
                children(part)[k],
                part,
            ) implies test_ready(l, here, q, #[trigger] children(part)[k], depth + 1) by {
            lemma_tree_ready(l, i, q, children(part)[k], depth + 1);
        }
        assert(super::listed::array_ready(l, here, q, part, depth)) by {
            reveal(super::listed::array_ready);
        }
        assert(super::funcs::call_ready(l, here, q, part, depth)) by {
            reveal(super::funcs::call_ready);
        }
    } else {
        let path = literal_compared(part)->Some_0;
        lemma_compared_ready(l, i, q, part, path, depth);
    }
}

/// Whether no two lines assign one placeholder from fields of one variable.
pub(super) open spec fn assigned_once(query: Query) -> bool {
    forall|e: int, f: int, x: Text| #[trigger]
        defines(query, e, x) && #[trigger] defines(query, f, x) && defined(
            line_at(query, e),
        )->Some_0.1.of@ == defined(line_at(query, f))->Some_0.1.of@ ==> e == f
}

/// Then `definitions` writes no filter, only columns.
proof fn lemma_once(m: Made, query: Query, i: int)
    requires
        made_right(m, query),
        plain_lines(query),
        assigned_once(query),
        0 <= i < m.was.inputs@.len(),
    ensures
        m.by.filters[i].len() == 0,
{
    hide(writes_told);
    hide(sorted_told);
    hide(reads_right);
    hide(sorts);
    let wrote = m.by.filters[i];
    if wrote.len() > 0 {
        assert(just_those(wrote, m.steps.len() as int, test_on(m.steps, i)));
        let s = wrote[0];
        assert(test_on(m.steps, i)(s));
        let before = m.steps.take(s);
        assert(step_right(m.sides, before, m.steps[s]));
        let name = m.sides[m.steps[s].side as int].name@;
        let k = choose|k: int|
            0 <= k < before.len() && (#[trigger] before[k]).input == m.steps[s].input
                && m.sides[before[k].side as int].name@ == name;
        assert(before[k] == m.steps[k]);
        lemma_step_line(m, query, s);
        lemma_step_line(m, query, k);
        let c = condition_of(m.sides, m.steps, k) as int;
        let d = condition_of(m.sides, m.steps, s) as int;
        assert(defines(query, m.at[c], name) && defines(query, m.at[d], name));
        assert(m.at[c] == m.at[d]);
        assert(c == d);
        assert(super::given::is_said(m.sides, before, d as usize, m.steps[s].input));
    }
}

/// The line of a column is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_column_read(
    m: Made,
    ctx: Ctx,
    i: int,
    r: Reads,
    t: Tuple,
    b: Bound,
    k: int,
    n: int,
    x: Text,
    other: Part,
)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        0 <= i < m.was.inputs@.len(),
        paths_read(m, ctx, i, r),
        bare_row(r, t, b),
        0 <= k < cols_of(m, i).len(),
        0 <= n <= k,
        says_side(line_at(ctx.query, cols_of(m, i)[k]), x, other),
    ensures
        ready(
            m.l,
            Level::Below(i as usize),
            own_ask(ctx, var_of(m, i), b, cols_of(m, i), n),
            other,
            0,
        ),
{
    hide(ready);
    hide(path_read);
    hide(own_held);
    hide(bare_row);
    hide(sorts);
    hide(sorted_told);
    hide(reads_right);
    hide(writes_told);
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let wrote = m.by.bound[i];
    assert(just_those(wrote, m.steps.len() as int, column_on(m.steps, i)));
    assert(column_on(m.steps, i)(wrote[k]));
    lemma_step_line(m, ctx.query, wrote[k]);
    let path = defined(line_at(ctx.query, cols[k]))->Some_0.1;
    assert(is_line(ctx.query, cols[k]));
    assert(other.is == Kind::Field(path));
    let q = own_ask(ctx, v, b, cols, n);
    assert(path_read(m.l, i, q, path));
    lemma_path_ready(m.l, i, q, other, path, 0);
}

/// The line of a filter is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_filter_read(m: Made, ctx: Ctx, i: int, r: Reads, t: Tuple, b: Bound, g: int)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        literal_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        assigned_once(ctx.query),
        0 <= i < m.was.inputs@.len(),
        paths_read(m, ctx, i, r),
        bare_row(r, t, b),
        0 <= g < m.now.filters@[i]@.len(),
    ensures
        test_ready(
            m.l,
            Level::Below(i as usize),
            own_ask(ctx, var_of(m, i), b, cols_of(m, i), cols_of(m, i).len() as int),
            line_at(ctx.query, filter_line(m, i, g)),
            0,
        ),
{
    hide(test_ready);
    hide(path_read);
    hide(own_held);
    hide(bare_row);
    hide(sorted_told);
    hide(reads_right);
    hide(writes_told);
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    lemma_same_sizes(m);
    lemma_sorted_sizes(m);
    lemma_once(m, ctx.query, i);
    let sorted = m.sorting.filters[i];
    assert(m.now.filters@[i]@.len() == m.had.filters@[i]@.len() + sorted.len());
    assert(just_those(sorted, m.lines.len() as int, filters_on(m.sorting.places, i)));
    let c = sorted[g];
    assert(filters_on(m.sorting.places, i)(c));
    lemma_below(m, ctx.query, i, c);
    let e = m.at[c];
    assert(e == filter_line(m, i, g));
    assert(is_line(ctx.query, e));
    assert(defined(line_at(ctx.query, e)) is None);
    let q = own_ask(ctx, v, b, cols, cols.len() as int);
    let path = compared(line_at(ctx.query, e))->Some_0;
    assert(path_read(m.l, i, q, path));
    lemma_tree_ready(m.l, i, q, line_at(ctx.query, e), 0);
}

/// What the theorems ask of the lowering's reading of the lines ([`lines_ready`]), from what is
/// plain of the paths, where no variable assigns a placeholder twice.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub(super) proof fn lemma_lines_ready(m: Made, ctx: Ctx, i: int, r: Reads)
    requires
        made_right(m, ctx.query),
        plain_lines(ctx.query),
        ordinary_lines(ctx.query),
        literal_lines(ctx.query),
        finds_inputs(m.was, ctx.query),
        0 <= i < m.was.inputs@.len(),
        assigned_once(ctx.query),
        paths_read(m, ctx, i, r),
    ensures
        lines_ready(m, ctx, i, r),
{
    hide(made_right);
    hide(plain_lines);
    hide(ordinary_lines);
    hide(literal_lines);
    hide(finds_inputs);
    hide(assigned_once);
    hide(paths_read);
    hide(ready);
    hide(test_ready);
    hide(own_ask);
    hide(bare_row);
    hide(filter_line);
    hide(cols_of);
    hide(var_of);
    hide(says_side);
    hide(line_at);
    let (cols, v) = (cols_of(m, i), var_of(m, i));
    let here = Level::Below(i as usize);
    assert forall|t: Tuple, b: Bound, k: int, n: int, x: Text, other: Part|
        #![trigger bare_row(r, t, b), own_ask(ctx, v, b, cols, n), says_side(line_at(ctx.query, cols[k]), x, other)]
        bare_row(r, t, b) && 0 <= k < cols.len() && 0 <= n <= k && says_side(
            line_at(ctx.query, cols[k]),
            x,
            other,
        ) implies ready(m.l, here, own_ask(ctx, v, b, cols, n), other, 0) by {
        lemma_column_read(m, ctx, i, r, t, b, k, n, x, other);
    }
    assert forall|t: Tuple, b: Bound, g: int| #[trigger]
        bare_row(r, t, b) && 0 <= g < m.now.filters@[i]@.len() implies #[trigger] test_ready(
        m.l,
        here,
        own_ask(ctx, v, b, cols, cols.len() as int),
        line_at(ctx.query, filter_line(m, i, g)),
        0,
    ) by {
        lemma_filter_read(m, ctx, i, r, t, b, g);
    }
}

// ---- What `Lowering::events` gives
/// A line about one event is of a kind that is proved.
proof fn lemma_compared_covered(part: Part)
    requires
        compared(part) is Some,
    ensures
        covered_truth(part, 0),
        line_covered(part),
{
    assert(super::lone::own_line(part, compared(part)->Some_0));
}

/// An ordinary line is of a kind that is proved.
proof fn lemma_line_covered(part: Part)
    requires
        literal_compared(part) is Some || defined(part) is Some,
    ensures
        covered_truth(part, 0),
        line_covered(part),
{
    use super::boxes::{simple, simple_one};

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
    let path = compared(part)->Some_0;
    let all = preorder(part);
    assert(super::lone::own_line(part, path));
    super::lone::lemma_nodes_read(part, path.of@);
    assert forall|k: int| 0 <= k < all.len() implies !((#[trigger] all[k]).is is Variable) && !(
    all[k].is is Word) by {
        assert(super::lone::node_reads(all[k], path.of@));
    }
    super::lone::lemma_no_names(all);
    let n = input_of(l, path.of@)->Some_0 as usize;
    let k = choose|k: int| 0 <= k < all.len() && (#[trigger] all[k]).is == Kind::Field(path);
    assert(super::given::reads_input(l, all[k], n));
    assert(super::given::some_reads(l, all, n));
    assert forall|i: usize| #[trigger] super::given::some_reads(l, all, i) implies i == n by {
        let j = choose|j: int|
            0 <= j < all.len() && super::given::reads_input(l, #[trigger] all[j], i);
        assert(super::lone::node_reads(all[j], path.of@));
    }
}

/// What `Lowering::events` gives for an ordinary query is what the theorems ask
/// ([`made_right`]): the columns and filters that the joins get are those that the lines were made
/// into, and no line is a key or a condition.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_events_made(
    l: Lowering,
    is: Lowering,
    query: Query,
    r: Events,
    last: Events,
)
    requires
        only_filters(r, last),
        are_sorted(l, is, query.events@, query.condition@, r),
        proved_in(l),
        l.inputs@.len() > 0,
        l.placeholders.entries().len() == 0,
        plain_lines(query),
        ordinary_lines(query),
        one_each(l, query),
        finds_inputs(l, query),
    ensures
        exists|m: Made| #[trigger]
            made_right(m, query) && m.l == is && m.now == r && m.last == last && m.was.inputs
                == l.inputs && m.was.rows == l.rows && m.was.search == l.search && m.was.profile
                == l.profile && m.was.outcomes == l.outcomes && m.was.keys == l.keys
                && m.was.defined == l.defined && finds_inputs(m.was, query)
                && m.was.session.source() == l.session.source(),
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
        sorted_from(l, mid, is, query.events@, query.condition@, lines, used, had, r);
    let at = lemma_sorted_query(l, mid, is, query, lines, used, had, r);
    let (from, none) = choose|from: Lowering, none: Events| #[trigger]
        defined_from(l, from, mid, lines, query.condition@, none, had);
    let (marked, sides, steps, by) = choose|
        marked: Lowering,
        sides: Seq<Side>,
        steps: Seq<Step>,
        by: Writing,
    | #[trigger]
        defined_by(from, marked, mid, lines, none, had, sides, steps, by) && by.said
            == query.condition@;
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
        if defined(*lines[n]) is None {
            lemma_compared_covered(*lines[n]);
        } else {
            lemma_line_covered(*lines[n]);
        }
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
        last,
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
    last: Events,
)
    requires
        query.events@.len() == 3,
        forall|i: int| 0 <= i < 3 ==> (#[trigger] query.events@[i]).says is Part,
        defined(line_at(query, 0)) == Some((ip, a)),
        defined(line_at(query, 1)) == Some((ip, b)),
        line_at(query, 2).is matches Kind::Compare(left, Sign::Eq, right, false) && left.is
            == Kind::Field(c) && plain_literal(*right) && right.is is Text,
        of_event(c),
        a.of@ != b.of@,
        input_of(l, a.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, b.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, c.of@) matches Some(n) && 0 <= n <= usize::MAX,
        input_of(l, ip) is None,
        !l.outcomes.has(ip),
        proved_in(l),
        l.inputs@.len() > 0,
        l.placeholders.entries().len() == 0,
        are_sorted(l, is, query.events@, query.condition@, r),
        only_filters(r, last),
    ensures
        plain_lines(query),
        ordinary_lines(query),
        literal_lines(query),
        assigned_once(query),
        exists|m: Made| #[trigger]
            made_right(m, query) && m.l == is && m.now == r && m.last == last && finds_inputs(
                m.was,
                query,
            ),
{
    super::stood::lemma_ordinary(l, query, a, b, line_at(query, 2), ip);
    assert(literal_compared(line_at(query, 2)) == Some(c));
    lemma_literal_own(line_at(query, 2), c);
    assert forall|i: int| #[trigger] is_test(query, i) implies compared(line_at(query, i)) == Some(
        c,
    ) && literal_tree(line_at(query, i), 0) by {
        assert(i == 2);
    }
    assert(finds_inputs(l, query));
    lemma_events_made(l, is, query, r, last);
}

} // verus!
