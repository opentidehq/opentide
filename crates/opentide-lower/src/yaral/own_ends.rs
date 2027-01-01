//! The ends of a window in the columns of the joined rows.
//!
//! An ordinary rule groups by the start of its window, and of a hop by its end too. Both are read
//! of the first input that has a time (`Lowering::timed_first`). What is proved: on each joined row
//! of a member of a window those columns have that window's ends, whether the query joins several
//! inputs ([`lemma_joined_ends`]) or has one ([`lemma_lone_ends`]). What stays a premise is of the
//! events: that the end of each window is a time that fits (`fits`), which the code asks where it
//! adds the length of a block to its start.
//!
//! Only code that Verus alone reads: a normal build has none of it.
use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::World;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Text, Value, column, one, value_at, with};
use opentide_yaral::reading::Window as Matched;
use vstd::prelude::*;

use super::by_window::{all_panes, lemma_pane_start, one_pane};
use super::carried::{above, carried_row, is_carried, only_carried};
use super::entire::own_in;
use super::fed::Fed;
use super::fits::{carried_name, has_own, read_term};
use super::grouping::{has_bounds, is_wide};
use super::joins::{events_at, may_time};
use super::joint::{has_all, lemma_joint_rows, named_apart, row_of_pick, rows_apart};
use super::linked::{Chained, input_at, inputs_at, lemma_column_at};
use super::meaning::stages::events::{Bound, Ctx as Pages, Member, Picks};
use super::meaning::stages::groups::{Span, spans_of};
use super::paired::joint;
use super::query::{Window, WindowKind};
use super::read_rows::row_is;
use super::single::{lone_in, lone_row};
use super::spans::{Lie, lemma_span_at, lemma_stamped, lies, stamped};
use super::windowed::{paned_in_some, paned_row, under_window};
use super::{Ctx, Lowering};
use crate::told::lemma_plain_gives;

verus! {

/// A row with the columns of a hop has its end.
proof fn lemma_stamped_end(l: Lie, t: Tuple, start: int)
    requires
        l.hop,
    ensures
        value_at(stamped(l, t, start).row, "$we"@) == Value::Time(start + l.size),
{
    let first = with(t.row, "$ws"@, Value::Time(start));
    lemma_with(first, "$we"@, Value::Time(start + l.size), "$we"@);
}

/// A row that a join takes of an input with hops has the end of its own.
proof fn lemma_pane_end(f: Fed, l: Lie, start: int, u: Tuple, b: Bound)
    requires
        paned_row(f, Some(l), start, u, b),
        has_own(f.reads.input.source),
        l.hop,
    ensures
        value_at(u.row, above(f.reads.input, "$we"@)) == Value::Time(start + l.size),
{
    let low = choose|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && u.behind == low.behind && carried_row(
            f.reads.input,
            f.names,
            under_window(Some(l), start, low).row,
            u.row,
        ) && only_carried(f.reads.input, f.names, u.row);
    let mid = under_window(Some(l), start, low);
    lemma_stamped_end(l, low, start);
    reveal_strlit("$ph.");
    reveal_strlit("$we");
    assert(is_carried(f.reads.input, "$we"@));
    assert(!"$ph."@.is_prefix_of("$we"@)) by {
        if "$ph."@.is_prefix_of("$we"@) {
            assert("$ph."@.len() <= "$we"@.len());
        }
    }
    lemma_column_at(mid.row, "$we"@);
}

/// The term that reads a column of a row gives what stands there.
proof fn lemma_term_gives(l: Lowering, first: int, name: Text, w: World, here: Scope, t: int)
    requires
        value_at(here.row, carried_name(l, first, name)) == Value::Time(t),
    ensures
        crate::told::gives(w, read_term(l, first, name, Ctx::Above), here, Value::Time(t)),
{
    lemma_column_at(here.row, carried_name(l, first, name));
    lemma_plain_gives(w, read_term(l, first, name, Ctx::Above), here, Value::Time(t));
}

/// With several inputs the columns of the window have the name of their input before them.
proof fn lemma_ends_named(l: Lowering, first: int)
    requires
        0 <= first < l.inputs@.len(),
        l.inputs@.len() > 1,
    ensures
        carried_name(l, first, "$ws"@) == above(l.inputs@[first], "$ws"@),
        carried_name(l, first, "$we"@) == above(l.inputs@[first], "$we"@),
{
    reveal_strlit("$ph.");
    reveal_strlit("$ws");
    reveal_strlit("$we");
    assert("$ph."@.len() == 4 && "$ws"@.len() == 3 && "$we"@.len() == 3);
}

/// What the columns have is what the last keys ask.
proof fn lemma_has_bounds(
    l: Lowering,
    first: int,
    window: Window,
    ctx: Pages,
    asked: Matched,
    lie: Lie,
    w: World,
    here: Scope,
    span: Span,
)
    requires
        lies(ctx.base.env, asked, lie),
        asked.seconds == Some(window.seconds),
        is_wide(window.seconds as int),
        window.kind is Hop ==> asked.kind is Hop,
        spans_of(ctx, asked).contains(span),
        fits(span.end),
        value_at(here.row, carried_name(l, first, "$ws"@)) == Value::Time(span.start),
        lie.hop ==> value_at(here.row, carried_name(l, first, "$we"@)) == Value::Time(
            span.start + lie.size,
        ),
    ensures
        has_bounds(l, first, window.kind, window.seconds as int, w, here, span),
{
    lemma_span_at(ctx, asked, lie, span);
    lemma_term_gives(l, first, "$ws"@, w, here, span.start);
    if window.kind is Hop {
        lemma_term_gives(l, first, "$we"@, w, here, span.end);
    }
}

/// A row of the joins has the ends of the window of each input with a time.
#[verifier::spinoff_prover]
proof fn lemma_joint_ends(
    inputs: Seq<super::fields::Input>,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    lie: Lie,
    start: int,
    t: Tuple,
    p: Picks,
    k: int,
)
    requires
        0 <= k < vars.len(),
        vars.len() == inputs.len(),
        vars.no_duplicates(),
        named_apart(inputs),
        rows_apart(inputs, all_panes(feds, panes)),
        joint(vars, one_pane(feds, panes, start), vars.len() as int)(t, p),
        feds[k].reads.input == inputs[k],
        panes[k] == Some(lie),
        has_own(inputs[k].source),
    ensures
        value_at(t.row, above(inputs[k], "$ws"@)) == Value::Time(start),
        lie.hop ==> value_at(t.row, above(inputs[k], "$we"@)) == Value::Time(start + lie.size),
{
    let own = one_pane(feds, panes, start);
    let all = all_panes(feds, panes);
    assert forall|i: int, u: Tuple, b: Bound, name: Text|
        #![trigger own(i, u, b), opentide_semantics::value::holds(u.row, name)]
        0 <= i < inputs.len() && own(i, u, b) && opentide_semantics::value::holds(
            u.row,
            name,
        ) implies super::joint::of_placeholder(name) || exists|of: Text|
        name == #[trigger] above(inputs[i], of) by {
        assert(paned_row(feds[i], panes[i], start, u, b));
        assert(paned_in_some(feds[i], panes[i], u, b));
        assert(all(i, u, b));
    }
    let rows = lemma_joint_rows(inputs, vars, own, vars.len() as int, t, p);
    assert(row_of_pick(vars, own, rows, p, k));
    let b = p[vars[k]];
    assert(paned_row(feds[k], panes[k], start, rows[k], b));
    lemma_pane_start(feds[k], lie, start, rows[k], b);
    if lie.hop {
        lemma_pane_end(feds[k], lie, start, rows[k], b);
    }
    assert(value_at(t.row, above(inputs[k], "$ws"@)) == value_at(
        rows[k].row,
        above(inputs[k], "$ws"@),
    ));
    assert(value_at(t.row, above(inputs[k], "$we"@)) == value_at(
        rows[k].row,
        above(inputs[k], "$we"@),
    ));
}

/// The joined rows of a window have its ends in the columns that the group reads.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_ends(
    last: Lowering,
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    lie: Lie,
    first: int,
    window: Window,
    ctx: Pages,
    asked: Matched,
    w: World,
    here: Scope,
    t: Tuple,
    span: Span,
    m: Member,
    k: int,
)
    requires
        last.inputs == l.inputs,
        l.inputs@.len() > 1,
        vars.len() == chain.len(),
        vars.no_duplicates(),
        named_apart(inputs_at(l, chain)),
        rows_apart(inputs_at(l, chain), all_panes(feds, panes)),
        0 <= k < chain.len(),
        chain[k].0 == first,
        events_at(l, first),
        feds[k].reads.input == input_at(l, chain, k),
        panes[k] == Some(lie),
        lies(ctx.base.env, asked, lie),
        asked.seconds == Some(window.seconds),
        is_wide(window.seconds as int),
        window.kind is Hop ==> asked.kind is Hop,
        spans_of(ctx, asked).contains(span),
        fits(span.end),
        own_in(ctx, vars, feds, panes)(Some(span))(t, m),
        t.row == here.row,
    ensures
        has_bounds(last, first, window.kind, window.seconds as int, w, here, span),
{
    hide(rows_apart);
    hide(named_apart);
    let inputs = inputs_at(l, chain);
    lemma_joint_ends(inputs, vars, feds, panes, lie, span.start, t, m.picks, k);
    lemma_ends_named(last, first);
    lemma_has_bounds(last, first, window, ctx, asked, lie, w, here, span);
}

/// The same of the rows of the one input of a query, whose columns have no name before them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_lone_ends(
    last: Lowering,
    vars: Seq<Text>,
    f: Fed,
    lie: Lie,
    first: int,
    window: Window,
    ctx: Pages,
    asked: Matched,
    w: World,
    here: Scope,
    t: Tuple,
    span: Span,
    m: Member,
)
    requires
        last.inputs@.len() == 1,
        vars.len() == 1,
        lies(ctx.base.env, asked, lie),
        asked.seconds == Some(window.seconds),
        is_wide(window.seconds as int),
        window.kind is Hop ==> asked.kind is Hop,
        spans_of(ctx, asked).contains(span),
        fits(span.end),
        lone_in(ctx, vars, f, lie)(Some(span))(t, m),
        t.row == here.row,
    ensures
        has_bounds(last, first, window.kind, window.seconds as int, w, here, span),
{
    let own = super::single::lone_own(f, lie, span.start);
    assert(joint(vars, own, 1)(t, m.picks));
    let b = choose|b: Bound| #[trigger]
        own(0, t, b) && m.picks == Map::<Text, Bound>::empty().insert(vars[0], b);
    assert(lone_row(f, lie, span.start, t, b));
    let low = choose|low: Tuple| #[trigger]
        row_is(f.reads, low, b) && super::spans::own_starts(
            lie,
            super::windowed::time_of()(low.row),
        ).contains(span.start) && t == stamped(lie, low, span.start);
    lemma_stamped(lie, low, span.start);
    if lie.hop {
        lemma_stamped_end(lie, low, span.start);
    }
    lemma_has_bounds(last, first, window, ctx, asked, lie, w, here, span);
}

} // verus!
