//! What a plan asks of its sources (`asks_for`), one step at a time: by each
//! of its parts, and by the plan a `ref` names. So a program finds it by going
//! through each plan once, with all that is asked of the plan at that point.

use vstd::prelude::*;

use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::formed::is_height;
#[cfg(verus_keep_ghost)]
use crate::lineage::{asked, need, plan_need};
use crate::module::*;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::{At, Way, at, part_at, parts};
#[cfg(verus_keep_ghost)]
use crate::sources::*;
use crate::value::*;

verus! {

/// What a node asks for two lists of columns is what it does for each.
pub proof fn lemma_need_both(of: Part, i: int, a: Columns, b: Columns)
    ensures
        need(of, i, a.and(b)) == need(of, i, a).and(need(of, i, b)),
{
    hide(crate::owned::own_asks);
    hide(crate::owned::own_on_side);
    let (all, both) = (need(of, i, a.and(b)), need(of, i, a).and(need(of, i, b)));
    assert(all.names =~= both.names);
}

/// So does a way.
pub proof fn lemma_asked_both(of: Part, a: Columns, b: Columns, way: Way)
    ensures
        asked(of, a.and(b), way) == asked(of, a, way).and(asked(of, b, way)),
    decreases way.len(),
{
    hide(need);
    hide(parts);
    if way.len() > 0 && way[0] < parts(of).len() {
        let i = way[0] as int;
        lemma_need_both(of, i, a, b);
        lemma_asked_both(parts(of)[i].0, need(of, i, a), need(of, i, b), way.skip(1));
    }
}

/// And a plan of the events of a source.
pub proof fn lemma_asks_both(
    m: Module,
    of: Part,
    a: Columns,
    b: Columns,
    source: Text,
    left: nat,
    column: Option<Text>,
)
    ensures
        asks_for(m, of, a.and(b), source, left, column) == (asks_for(m, of, a, source, left, column)
            || asks_for(m, of, b, source, left, column)),
    decreases left,
{
    hide(asked);
    hide(crate::alert::is_named);
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies {
        let (x, y, both) = (asked(of, a, way), asked(of, b, way), asked(of, a.and(b), way));
        &&& both == x.and(y)
        &&& has_column(both, column) == (has_column(x, column) || has_column(y, column))
        &&& match part_at(of, way)->0 {
            Part::Plan(Plan::Ref { plan }) => left > 0 ==> {
                let (next, less) = (Part::Plan(m.plans[plan]), (left - 1) as nat);
                asks_for(m, next, both, source, less, column) == (asks_for(
                    m,
                    next,
                    x,
                    source,
                    less,
                    column,
                ) || asks_for(m, next, y, source, less, column))
            },
            _ => true,
        }
    } by {
        let (x, y) = (asked(of, a, way), asked(of, b, way));
        lemma_asked_both(of, a, b, way);
        if let Part::Plan(Plan::Ref { plan }) = part_at(of, way)->0 {
            if left > 0 {
                lemma_asks_both(
                    m,
                    Part::Plan(m.plans[plan]),
                    x,
                    y,
                    source,
                    (left - 1) as nat,
                    column,
                );
            }
        }
    }
}

/// As many `ref`s to go through as the plan has height are enough.
proof fn lemma_enough(
    m: Module,
    height: Map<Text, nat>,
    name: Text,
    columns: Columns,
    source: Text,
    a: nat,
    b: nat,
    column: Option<Text>,
)
    requires
        is_height(m, height),
        m.plans.contains_key(name),
        height[name] <= a,
        height[name] <= b,
    ensures
        asks_for(m, Part::Plan(m.plans[name]), columns, source, a, column) == asks_for(
            m,
            Part::Plan(m.plans[name]),
            columns,
            source,
            b,
            column,
        ),
    decreases height[name],
{
    hide(asked);
    hide(crate::alert::is_named);
    let of = Part::Plan(m.plans[name]);
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies match part_at(of, way)->0 {
        Part::Plan(Plan::Ref { plan }) => a > 0 && b > 0 && (m.plans.contains_key(plan) ==> {
            let (next, here) = (Part::Plan(m.plans[plan]), asked(of, columns, way));
            asks_for(m, next, here, source, (a - 1) as nat, column) == asks_for(
                m,
                next,
                here,
                source,
                (b - 1) as nat,
                column,
            )
        }),
        _ => true,
    } by {
        if let Part::Plan(Plan::Ref { plan }) = part_at(of, way)->0 {
            assert(at(m, At { plan: name, way }) == Some(Part::Plan(Plan::Ref { plan })));
            if m.plans.contains_key(plan) {
                lemma_enough(
                    m,
                    height,
                    plan,
                    asked(of, columns, way),
                    source,
                    (a - 1) as nat,
                    (b - 1) as nat,
                    column,
                );
            }
        }
    }
}

/// A `ref` asks what the plan it names does.
pub proof fn lemma_asks_ref(
    m: Module,
    plan: Text,
    columns: Columns,
    source: Text,
    column: Option<Text>,
)
    requires
        crate::formed::no_plan_refers_to_itself(m),
        m.plans.contains_key(plan),
    ensures
        asks_for(m, Part::Plan(Plan::Ref { plan }), columns, source, m.plans.dom().len(), column)
            == asks_for(m, Part::Plan(m.plans[plan]), columns, source, m.plans.dom().len(), column),
{
    let height = choose|height: Map<Text, nat>| #[trigger] is_height(m, height);
    let left = m.plans.dom().len();
    let of = Part::Plan(Plan::Ref { plan });
    assert(height[plan] < left);
    lemma_enough(m, height, plan, columns, source, (left - 1) as nat, left, column);
    let none: Way = Seq::empty();
    assert(part_at(of, none) == Some(of));
    assert(asked(of, columns, none) == columns);
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies way == none by {
        assert(parts(of).len() == 0);
        assert(way =~= none);
    }
}

/// Any other part asks what it names itself, and what each of its own parts
/// does.
pub proof fn lemma_asks_parts(
    m: Module,
    of: Part,
    columns: Columns,
    source: Text,
    left: nat,
    column: Option<Text>,
)
    requires
        !(of matches Part::Plan(Plan::Ref { .. })),
    ensures
        asks_for(m, of, columns, source, left, column) == {
            ||| crate::alert::is_named(of, source) && has_column(columns, column)
            ||| exists|i: int|
                0 <= i < parts(of).len() && asks_for(
                    m,
                    (#[trigger] parts(of)[i]).0,
                    need(of, i, columns),
                    source,
                    left,
                    column,
                )
        },
{
    hide(parts);
    hide(need);
    hide(crate::alert::is_named);
    let none: Way = Seq::empty();
    assert(part_at(of, none) == Some(of));
    assert(asked(of, columns, none) == columns);
    if asks_for(m, of, columns, source, left, column) {
        let way = choose|way: Way| #[trigger]
            part_at(of, way) is Some && match part_at(of, way)->0 {
                Part::Plan(Plan::Ref { plan }) => left > 0 && m.plans.contains_key(plan)
                    && asks_for(
                    m,
                    Part::Plan(m.plans[plan]),
                    asked(of, columns, way),
                    source,
                    (left - 1) as nat,
                    column,
                ),
                part => crate::alert::is_named(part, source) && has_column(
                    asked(of, columns, way),
                    column,
                ),
            };
        if way.len() == 0 {
            assert(way =~= none);
        } else {
            let i = way[0] as int;
            let (own, rest) = (parts(of)[i].0, way.skip(1));
            assert(part_at(own, rest) == part_at(of, way));
            assert(asked(own, need(of, i, columns), rest) == asked(of, columns, way));
            assert(asks_for(m, own, need(of, i, columns), source, left, column));
        }
    }
    assert forall|i: int|
        0 <= i < parts(of).len() && asks_for(
            m,
            (#[trigger] parts(of)[i]).0,
            need(of, i, columns),
            source,
            left,
            column,
        ) implies asks_for(m, of, columns, source, left, column) by {
        let own = parts(of)[i].0;
        let rest = choose|way: Way| #[trigger]
            part_at(own, way) is Some && match part_at(own, way)->0 {
                Part::Plan(Plan::Ref { plan }) => left > 0 && m.plans.contains_key(plan)
                    && asks_for(
                    m,
                    Part::Plan(m.plans[plan]),
                    asked(own, need(of, i, columns), way),
                    source,
                    (left - 1) as nat,
                    column,
                ),
                part => crate::alert::is_named(part, source) && has_column(
                    asked(own, need(of, i, columns), way),
                    column,
                ),
            };
        let way = seq![i as nat] + rest;
        assert(way.skip(1) =~= rest);
        assert(part_at(of, way) == part_at(own, rest));
        assert(asked(of, columns, way) == asked(own, need(of, i, columns), rest));
    }
}

} // verus!
