//! **Lineage**, from plans to a trace: which columns of the events of each
//! source a plan asks for, through any `ref`, and that events that have the
//! same in those are one to it.

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alert::{is_named, is_read};
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::near;
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::keys::{first_in, last_in};
#[cfg(verus_keep_ghost)]
use crate::lineage::*;
use crate::meaning::World;
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::{self, event_row, named};
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::{Way, part_at};
use crate::value::*;
use crate::words::*;

verus! {

/// Whether some columns have one, or are the whole row where none is named.
pub open spec fn has_column(columns: Columns, column: Option<Text>) -> bool {
    match column {
        Some(column) => columns.names.contains(column),
        None => columns.whole,
    }
}

/// Whether a part, when some columns are asked of it, asks the events of a
/// source for one, or for the whole row: at the end of some way, by a node
/// that names the source, or by the plan it refers to.
pub open spec fn asks_for(
    m: Module,
    of: Part,
    columns: Columns,
    source: Text,
    left: nat,
    column: Option<Text>,
) -> bool
    decreases left,
{
    exists|way: Way| #[trigger]
        part_at(of, way) is Some && match part_at(of, way)->0 {
            Part::Plan(Plan::Ref { plan }) => left > 0 && m.plans.contains_key(plan) && asks_for(
                m,
                Part::Plan(m.plans[plan]),
                asked(of, columns, way),
                source,
                (left - 1) as nat,
                column,
            ),
            part => is_named(part, source) && has_column(asked(of, columns, way), column),
        }
}

/// What a part asks of the events of a source, when some columns are asked of
/// it.
pub open spec fn asks_source(
    m: Module,
    of: Part,
    columns: Columns,
    source: Text,
    left: nat,
) -> Columns {
    Columns {
        names: ISet::new(|c: Text| asks_for(m, of, columns, source, left, Some(c))),
        whole: asks_for(m, of, columns, source, left, None),
    }
}

/// What is asked of each source.
pub type Asks = spec_fn(Text) -> Columns;

/// Whether a part asks each source for no more than these.
pub open spec fn asks_within(m: Module, of: Part, columns: Columns, left: nat, most: Asks) -> bool {
    forall|source: Text| (#[trigger] asks_source(m, of, columns, source, left)).within(most(source))
}

/// Whether a module reads every source that a part names itself.
pub open spec fn is_of(m: Module, of: Part) -> bool {
    forall|way: Way, source: Text| #[trigger]
        part_at(of, way) is Some && #[trigger] is_named(part_at(of, way)->0, source) ==> is_read(
            m,
            source,
        )
}

/// Two events that are one to who asks for no more than these.
pub open spec fn events_same(a: Event, b: Event, most: Asks) -> bool {
    &&& a.id == b.id
    &&& a.source == b.source
    &&& a.time == b.time
    &&& a.arrived == b.arrived
    &&& near(event_row(a), event_row(b), most(a.source))
}

/// Those of some events that a module reads.
pub open spec fn read_of(m: Module, events: Seq<Event>) -> Seq<Event> {
    events.filter(|v: Event| is_read(m, v.source))
}

/// Whether two lists of events are one to a module: it reads as many of each,
/// and those have the same in what is asked of them.
pub open spec fn events_alike(m: Module, a: Seq<Event>, b: Seq<Event>, most: Asks) -> bool {
    let (a, b) = (read_of(m, a), read_of(m, b));
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> events_same(#[trigger] a[i], b[i], most)
}

/// Two lists, item by item.
pub open spec fn pairs<A, B>(a: Seq<A>, b: Seq<B>, r: spec_fn(A, B) -> bool) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> r(#[trigger] a[i], b[i])
}

/// What two lists keep pairs up as they did, when the same is kept of each.
pub proof fn kept_pairs<A, B>(
    a: Seq<A>,
    b: Seq<B>,
    f: spec_fn(A) -> bool,
    g: spec_fn(B) -> bool,
    r: spec_fn(A, B) -> bool,
)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> f(#[trigger] a[i]) == g(b[i]) && (f(a[i]) ==> r(a[i], b[i])),
    ensures
        pairs(a.filter(f), b.filter(g), r),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let (x, y) = (a.drop_last(), b.drop_last());
        assert forall|i: int| 0 <= i < x.len() implies f(#[trigger] x[i]) == g(y[i]) && (f(x[i])
            ==> r(x[i], y[i])) by {
            assert(x[i] == a[i]);
        }
        kept_pairs(x, y, f, g, r);
        assert(a.last() == a[a.len() - 1]);
    }
}

/// Keeping twice is keeping once.
pub proof fn kept_twice<A>(a: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    ensures
        a.filter(f).filter(g) == a.filter(|x: A| f(x) && g(x)),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        kept_twice(a.drop_last(), f, g);
        let kept = a.drop_last().filter(f);
        if f(a.last()) {
            assert(kept.push(a.last()).drop_last() =~= kept);
        }
    }
}

/// Which is kept first says nothing.
pub proof fn kept_either<A>(a: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    ensures
        a.filter(f).filter(g) == a.filter(g).filter(f),
    decreases a.len(),
{
    kept_twice(a, f, g);
    kept_twice(a, g, f);
    reveal(Seq::filter);
    kept_agree(a, |x: A| f(x) && g(x), |x: A| g(x) && f(x));
}

/// What is kept was there.
pub proof fn kept_from<A>(a: Seq<A>, f: spec_fn(A) -> bool, k: int)
    requires
        0 <= k < a.filter(f).len(),
    ensures
        a.contains(a.filter(f)[k]),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        let less = a.drop_last();
        if k < less.filter(f).len() {
            kept_from(less, f, k);
            let i = choose|i: int| 0 <= i < less.len() && less[i] == less.filter(f)[k];
            assert(a[i] == a.filter(f)[k]);
        } else {
            assert(a[a.len() - 1] == a.filter(f)[k]);
        }
    }
}

/// Two that say the same keep the same.
pub proof fn kept_agree<A>(a: Seq<A>, f: spec_fn(A) -> bool, g: spec_fn(A) -> bool)
    requires
        forall|i: int| 0 <= i < a.len() ==> f(#[trigger] a[i]) == g(a[i]),
    ensures
        a.filter(f) == a.filter(g),
    decreases a.len(),
{
    reveal(Seq::filter);
    if a.len() > 0 {
        assert forall|i: int| 0 <= i < a.drop_last().len() implies f(#[trigger] a.drop_last()[i])
            == g(a.drop_last()[i]) by {
            assert(a.drop_last()[i] == a[i]);
        }
        kept_agree(a.drop_last(), f, g);
        assert(a.last() == a[a.len() - 1]);
    }
}

/// Events stay alike when the same is kept of those that are read.
pub proof fn kept_alike(
    m: Module,
    a: Seq<Event>,
    b: Seq<Event>,
    most: Asks,
    f: spec_fn(Event) -> bool,
    g: spec_fn(Event) -> bool,
)
    requires
        events_alike(m, a, b, most),
        forall|i: int|
            0 <= i < read_of(m, a).len() ==> f(#[trigger] read_of(m, a)[i]) == g(read_of(m, b)[i]),
    ensures
        events_alike(m, a.filter(f), b.filter(g), most),
{
    hide(near);
    let read = |v: Event| is_read(m, v.source);
    kept_either(a, f, read);
    kept_either(b, g, read);
    kept_pairs(read_of(m, a), read_of(m, b), f, g, |x: Event, y: Event| events_same(x, y, most));
}

/// A source gives the same of events that are alike.
pub proof fn alike_near(
    m: Module,
    w: World,
    v: World,
    names: Seq<Text>,
    columns: Columns,
    most: Asks,
)
    requires
        events_alike(m, w.run.events, v.run.events, most),
        forall|source: Text| #[trigger]
            named(names, source) ==> is_read(m, source) && columns.within(most(source)),
    ensures
        sources_near(w, v, names, columns),
{
    hide(near);
    hide(named);
    hide(is_read);
    hide(event_row);
    let (a, b) = (w.run.events, v.run.events);
    assert forall|clock: Clock, from: Value, to: Value, edges: Edges|
        tables_near(
            #[trigger] nodes::source(a, names, clock, from, to, edges),
            nodes::source(b, names, clock, from, to, edges),
            columns,
        ) by {
        // What `source` keeps.
        let f = |v: Event|
            {
                let at = if clock is Time {
                    v.time
                } else {
                    v.arrived
                };
                &&& named(names, v.source)
                &&& match one(from) {
                    Value::Time(t) => t < at || (t == at && first_in(edges)),
                    _ => true,
                }
                &&& match one(to) {
                    Value::Time(t) => at < t || (t == at && last_in(edges)),
                    _ => true,
                }
            };
        let made = |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) };
        let read = |v: Event| is_read(m, v.source);
        kept_twice(a, read, f);
        kept_twice(b, read, f);
        kept_agree(a, |v: Event| read(v) && f(v), f);
        kept_agree(b, |v: Event| read(v) && f(v), f);
        let r = |x: Event, y: Event| x.id == y.id && near(event_row(x), event_row(y), columns);
        let (x, y) = (read_of(m, a), read_of(m, b));
        assert forall|i: int| 0 <= i < x.len() implies f(#[trigger] x[i]) == f(y[i]) && (f(x[i])
            ==> r(x[i], y[i])) by {
            assert(events_same(x[i], y[i], most));
            if f(x[i]) {
                crate::demand::lemma_fewer(
                    event_row(x[i]),
                    event_row(y[i]),
                    most(x[i].source),
                    columns,
                );
            }
        }
        kept_pairs(x, y, f, f, r);
        assert(nodes::source(a, names, clock, from, to, edges) == a.filter(f).map_values(made));
        assert(nodes::source(b, names, clock, from, to, edges) == b.filter(f).map_values(made));
        assert forall|i: int| 0 <= i < a.filter(f).len() implies r(
            #[trigger] a.filter(f)[i],
            b.filter(f)[i],
        ) by {}
    }
}

/// What a node asks, the part it is in does.
proof fn lemma_there(m: Module, of: Part, columns: Columns, source: Text, left: nat, way: Way)
    requires
        part_at(of, way) is Some,
        is_named(part_at(of, way)->0, source),
    ensures
        asked(of, columns, way).within(asks_source(m, of, columns, source, left)),
{
    hide(asked);
    hide(named);
    let here = asked(of, columns, way);
    assert forall|c: Option<Text>| #[trigger] has_column(here, c) implies asks_for(
        m,
        of,
        columns,
        source,
        left,
        c,
    ) by {}
    assert(has_column(here, None) == here.whole);
    assert forall|c: Text| #[trigger] here.names.contains(c) implies asks_for(
        m,
        of,
        columns,
        source,
        left,
        Some(c),
    ) by {
        assert(has_column(here, Some(c)));
    }
}

/// So does what a plan asks that the part refers to.
proof fn lemma_there_ref(
    m: Module,
    of: Part,
    columns: Columns,
    source: Text,
    left: nat,
    way: Way,
    plan: Text,
)
    requires
        part_at(of, way) == Some(Part::Plan(Plan::Ref { plan })),
        left > 0,
        m.plans.contains_key(plan),
    ensures
        asks_source(
            m,
            Part::Plan(m.plans[plan]),
            asked(of, columns, way),
            source,
            (left - 1) as nat,
        ).within(asks_source(m, of, columns, source, left)),
{
    hide(asked);
    hide(is_named);
    let (next, here) = (Part::Plan(m.plans[plan]), asked(of, columns, way));
    assert forall|c: Option<Text>| #[trigger]
        asks_for(m, next, here, source, (left - 1) as nat, c) implies asks_for(
        m,
        of,
        columns,
        source,
        left,
        c,
    ) by {
        reveal_with_fuel(asks_for, 2);
        assert(part_at(of, way) is Some);
    }
}

/// **To a plan, events are one that have the same in what it asks of them.**
pub proof fn alike_agree(m: Module, w: World, v: World, of: Part, columns: Columns, most: Asks)
    requires
        w.module == m,
        v.module == m,
        w.left == v.left,
        events_alike(m, w.run.events, v.run.events, most),
        asks_within(m, of, columns, w.left, most),
        is_of(m, of),
        forall|plan: Text| #[trigger]
            m.plans.contains_key(plan) ==> is_of(m, Part::Plan(m.plans[plan])),
    ensures
        agree(w, v, of, columns),
    decreases w.left,
{
    hide(events_alike);
    hide(sources_near);
    hide(named);
    hide(is_read);
    hide(asks_source);
    hide(asked);
    assert forall|way: Way| #[trigger] part_at(of, way) is Some implies match part_at(of, way)->0 {
        Part::Plan(Plan::Source { names, .. }) => sources_near(
            w,
            v,
            names,
            asked(of, columns, way),
        ),
        Part::Plan(Plan::Alerts { rule, .. }) => sources_near(
            w,
            v,
            seq!["alerts:"@ + rule],
            asked(of, columns, way),
        ),
        Part::Plan(Plan::Ref { plan }) => w.left > 0 && w.module.plans.contains_key(plan) ==> agree(
            w.deeper(),
            v.deeper(),
            Part::Plan(w.module.plans[plan]),
            asked(of, columns, way),
        ),
        _ => true,
    } by {
        let part = part_at(of, way)->0;
        let here = asked(of, columns, way);
        let names = match part {
            Part::Plan(Plan::Source { names, .. }) => names,
            Part::Plan(Plan::Alerts { rule, .. }) => seq!["alerts:"@ + rule],
            _ => Seq::empty(),
        };
        let leaf = match part {
            Part::Plan(Plan::Source { .. }) | Part::Plan(Plan::Alerts { .. }) => true,
            _ => false,
        };
        if leaf {
            assert forall|source: Text| #[trigger] named(names, source) implies is_read(m, source)
                && here.within(most(source)) by {
                assert(is_named(part, source));
                lemma_there(m, of, columns, source, w.left, way);
                assert(asks_source(m, of, columns, source, w.left).within(most(source)));
            }
            alike_near(m, w, v, names, here, most);
        }
        if let Part::Plan(Plan::Ref { plan }) = part {
            if w.left > 0 && m.plans.contains_key(plan) {
                let next = Part::Plan(m.plans[plan]);
                assert forall|source: Text|
                    (#[trigger] asks_source(m, next, here, source, (w.left - 1) as nat)).within(
                        most(source),
                    ) by {
                    lemma_there_ref(m, of, columns, source, w.left, way, plan);
                    assert(asks_source(m, of, columns, source, w.left).within(most(source)));
                }
                alike_agree(m, w.deeper(), v.deeper(), next, here, most);
            }
        }
    }
}

} // verus!
