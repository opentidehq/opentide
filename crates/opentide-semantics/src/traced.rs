//! `lineage`, `decides` and `reads` (specs/mir.md, "Three readings" and
//! "Verification"): what of the events a module reads, as a set, and the
//! theorem M6 about them.
#![cfg_attr(
    verus_keep_ghost,
    allow(
        missing_docs,
        reason = "Verus writes a method for each field of an enum, with no doc"
    )
)]

use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::alert::{is_read, meaning};
#[cfg(verus_keep_ghost)]
use crate::alerts_alike::*;
#[cfg(verus_keep_ghost)]
use crate::alerts_near::raised_near;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::{near, same_in};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::lineage::{asked, need};
use crate::module::*;
#[cfg(verus_keep_ghost)]
use crate::nodes::event_row;
use crate::part::Part;
#[cfg(verus_keep_ghost)]
use crate::part::{At, Way, at, part_at, parts};
#[cfg(verus_keep_ghost)]
use crate::sources::*;
use crate::value::*;
use crate::words::Depends;

verus! {

/// What is read of the events of a source.
pub ghost enum Taken {
    /// That they are there: their identities, their number and their times.
    Events,
    /// A column of each.
    Column(Text),
    /// Each whole, with the order its columns stand in.
    Row,
}

/// Something that is read of the events of a source.
pub ghost struct Source {
    /// The source.
    pub source: Text,
    /// What of them.
    pub taken: Taken,
}

/// Whether some columns have it.
pub open spec fn has_taken(columns: Columns, taken: Taken) -> bool {
    match taken {
        Taken::Events => true,
        Taken::Column(c) => columns.names.contains(c),
        Taken::Row => columns.whole,
    }
}

/// What is asked of each source that a module reads, as a set.
pub open spec fn as_sources(m: Module, asks: Asks) -> ISet<Source> {
    ISet::new(|s: Source| is_read(m, s.source) && has_taken(asks(s.source), s.taken))
}

/// Whether a part is a box whose answer depends on something outside the
/// module.
pub open spec fn is_outside(of: Part) -> bool {
    match of {
        Part::Term(Term::Opaque(call)) => call.reads is Outside,
        Part::Plan(Plan::Opaque { call, .. }) => call.reads is Outside,
        _ => false,
    }
}

/// Whether a module holds one: then no list of columns says all it reads.
pub open spec fn reads_outside(m: Module) -> bool {
    ||| exists|place: At| #[trigger] at(m, place) is Some && is_outside(at(m, place)->0)
    ||| exists|i: int, way: Way|
        #![trigger part_at(rule_parts(m, true)[i].0, way)]
        0 <= i < rule_parts(m, true).len() && part_at(rule_parts(m, true)[i].0, way) is Some
            && is_outside(part_at(rule_parts(m, true)[i].0, way)->0)
}

/// What the number and the times of the alerts, and which rows they have,
/// depend on.
pub open spec fn decides(m: Module) -> Option<ISet<Source>> {
    if reads_outside(m) {
        None
    } else {
        Some(as_sources(m, module_asks(m, Columns::none(), false)))
    }
}

/// That, and every value an alert shows.
pub open spec fn reads(m: Module) -> Option<ISet<Source>> {
    if reads_outside(m) {
        None
    } else {
        Some(as_sources(m, module_asks(m, each_column(), true)))
    }
}

/// One column.
pub open spec fn only(column: Text) -> Columns {
    Columns { names: iset![column], whole: false }
}

/// What a column of the rows of `main` is made from.
pub open spec fn traced(m: Module, column: Text) -> Asks {
    |source: Text|
        if m.plans.contains_key(entry()) {
            asks_source(m, Part::Plan(m.plans[entry()]), only(column), source, m.plans.dom().len())
        } else {
            Columns::none()
        }
}

/// **Lineage**: "where a column came from: a set of source columns".
pub open spec fn lineage(m: Module, column: Text) -> Option<ISet<Source>> {
    if reads_outside(m) {
        None
    } else {
        Some(as_sources(m, traced(m, column)))
    }
}

/// Whether two events have the same in what a set says of their source.
pub open spec fn same_taken(a: Event, b: Event, set: ISet<Source>) -> bool {
    &&& a.id == b.id
    &&& a.source == b.source
    &&& a.time == b.time
    &&& a.arrived == b.arrived
    &&& forall|s: Source| #[trigger]
        set.contains(s) && s.source == a.source ==> match s.taken {
            Taken::Events => true,
            Taken::Column(c) => same_in(event_row(a), event_row(b), c),
            Taken::Row => event_row(a) == event_row(b),
        }
}

/// Those of some events that a set speaks of.
pub open spec fn spoken_of(set: ISet<Source>, events: Seq<Event>) -> Seq<Event> {
    events.filter(|v: Event| set.contains(Source { source: v.source, taken: Taken::Events }))
}

/// Whether two traces agree on a set: they have the same times, and the same
/// events of the sources it speaks of, with the same in what it says of each.
pub open spec fn agree_on(set: ISet<Source>, t: Trace, u: Trace) -> bool {
    let (a, b) = (spoken_of(set, t.events), spoken_of(set, u.events));
    &&& t.times == u.times
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> same_taken(#[trigger] a[i], b[i], set)
}

/// Traces that agree on a set are one to who asks for no more.
proof fn agree_alike(m: Module, set: ISet<Source>, asks: Asks, t: Trace, u: Trace)
    requires
        agree_on(set, t, u),
        as_sources(m, asks).subset_of(set),
        forall|s: Source| #[trigger] set.contains(s) ==> is_read(m, s.source),
    ensures
        traces_alike(m, t, u, asks),
{
    hide(is_read);
    hide(event_row);
    let (f, g) = (
        |v: Event| set.contains(Source { source: v.source, taken: Taken::Events }),
        |v: Event| is_read(m, v.source),
    );
    assert forall|v: Event| #[trigger] f(v) == g(v) by {
        let s = Source { source: v.source, taken: Taken::Events };
        if is_read(m, v.source) {
            assert(as_sources(m, asks).contains(s));
        }
    }
    kept_agree(t.events, f, g);
    kept_agree(u.events, f, g);
    let (a, b) = (read_of(m, t.events), read_of(m, u.events));
    assert forall|i: int| 0 <= i < a.len() implies events_same(#[trigger] a[i], b[i], asks) by {
        let (x, y) = (a[i], b[i]);
        assert(same_taken(x, y, set));
        t.events.lemma_filter_pred(g, i);
        let columns = asks(x.source);
        if columns.whole {
            let s = Source { source: x.source, taken: Taken::Row };
            assert(as_sources(m, asks).contains(s));
            assert(set.contains(s));
        }
        assert forall|c: Text| #[trigger] columns.names.contains(c) implies same_in(
            event_row(x),
            event_row(y),
            c,
        ) by {
            let s = Source { source: x.source, taken: Taken::Column(c) };
            assert(as_sources(m, asks).contains(s));
            assert(set.contains(s));
        }
    }
}

/// **M6, of `reads`**: "two traces that agree on `reads(m)` have the same
/// `meaning`".
pub proof fn reads_is_right(m: Module, t: Trace, u: Trace, e: Env)
    requires
        reads(m) matches Some(set) && agree_on(set, t, u),
    ensures
        meaning(m, t, e) == meaning(m, u, e),
{
    hide(is_read);
    let asks = module_asks(m, each_column(), true);
    agree_alike(m, reads(m)->0, asks, t, u);
    lemma_reads(m, t, u, e);
}

/// **M6, of what `reads` leaves out**: "leaving out the events that `reads(m)`
/// does not speak of leaves it the same".
pub proof fn reads_is_all(m: Module, t: Trace, e: Env)
    requires
        reads(m) is Some,
    ensures
        meaning(m, t, e) == meaning(m, Trace { events: spoken_of(reads(m)->0, t.events), ..t }, e),
{
    hide(is_read);
    let set = reads(m)->0;
    let (f, g) = (
        |v: Event| set.contains(Source { source: v.source, taken: Taken::Events }),
        |v: Event| is_read(m, v.source),
    );
    kept_agree(t.events, f, g);
    lemma_unread(m, t, e);
}

/// These columns or those are asked of a part of one or of the other.
proof fn need_either(of: Part, i: int, a: Columns, b: Columns)
    ensures
        need(of, i, a.and(b)) == need(of, i, a).and(need(of, i, b)),
{
    let (both, each) = (need(of, i, a.and(b)), need(of, i, a).and(need(of, i, b)));
    assert(both.names =~= each.names);
    assert(both.whole == each.whole);
}

/// The same at the end of a way.
proof fn asked_either(of: Part, a: Columns, b: Columns, way: Way)
    ensures
        asked(of, a.and(b), way) == asked(of, a, way).and(asked(of, b, way)),
    decreases way.len(),
{
    hide(parts);
    hide(need);
    if way.len() == 0 || way[0] >= parts(of).len() {
    } else {
        let i = way[0] as int;
        need_either(of, i, a, b);
        asked_either(parts(of)[i].0, need(of, i, a), need(of, i, b), way.skip(1));
    }
}

/// So a source is asked for what one or the other asks of it.
proof fn asks_either(
    m: Module,
    of: Part,
    a: Columns,
    b: Columns,
    source: Text,
    left: nat,
    c: Option<Text>,
)
    requires
        asks_for(m, of, a.and(b), source, left, c),
    ensures
        asks_for(m, of, a, source, left, c) || asks_for(m, of, b, source, left, c),
    decreases left,
{
    hide(asked);
    hide(crate::alert::is_named);
    let way = choose|way: Way| #[trigger]
        part_at(of, way) is Some && match part_at(of, way)->0 {
            Part::Plan(Plan::Ref { plan }) => left > 0 && m.plans.contains_key(plan) && asks_for(
                m,
                Part::Plan(m.plans[plan]),
                asked(of, a.and(b), way),
                source,
                (left - 1) as nat,
                c,
            ),
            part => crate::alert::is_named(part, source) && has_column(asked(of, a.and(b), way), c),
        };
    asked_either(of, a, b, way);
    if let Part::Plan(Plan::Ref { plan }) = part_at(of, way)->0 {
        asks_either(
            m,
            Part::Plan(m.plans[plan]),
            asked(of, a, way),
            asked(of, b, way),
            source,
            (left - 1) as nat,
            c,
        );
    }
}

/// What a module asks when one column of its alerts' rows is asked of it is
/// what decides, and the lineage of the column.
proof fn lemma_parted(m: Module, column: Text)
    ensures
        as_sources(m, module_asks(m, only(column), false)).subset_of(
            as_sources(m, module_asks(m, Columns::none(), false)).union(
                as_sources(m, traced(m, column)),
            ),
        ),
{
    hide(is_read);
    hide(asks_for);
    hide(rule_parts);
    hide(of_consumed);
    hide(guards);
    let (one, none) = (only(column), Columns::none());
    let (whole, few) = (of_main(m, one, false), of_main(m, none, false));
    assert(whole == one.and(few)) by {
        assert(whole.names =~= one.and(few).names);
    }
    assert forall|source: Text, c: Option<Text>| #[trigger]
        module_asks_for(m, one, false, source, c) implies module_asks_for(m, none, false, source, c)
        || (m.plans.contains_key(entry()) && asks_for(
        m,
        Part::Plan(m.plans[entry()]),
        one,
        source,
        m.plans.dom().len(),
        c,
    )) by {
        let left = m.plans.dom().len();
        if m.plans.contains_key(entry()) {
            let of = Part::Plan(m.plans[entry()]);
            if asks_for(m, of, whole, source, left, c) {
                asks_either(m, of, one, few, source, left, c);
            }
        }
    }
    let all = as_sources(m, module_asks(m, one, false));
    let (a, b) = (as_sources(m, module_asks(m, none, false)), as_sources(m, traced(m, column)));
    assert forall|s: Source| #[trigger] all.contains(s) implies a.union(b).contains(s) by {
        let c = match s.taken {
            Taken::Column(c) => Some(c),
            _ => None,
        };
        if !(s.taken is Events) {
            assert(module_asks_for(m, one, false, s.source, c));
        }
    }
}

/// **M6, of `decides` and `lineage`**: "two that agree on `decides(m)` and on
/// the lineage of a column have the same alerts with the same values in that
/// column, whatever the others hold".
pub proof fn lineage_is_right(m: Module, rule: Alert, column: Text, t: Trace, u: Trace, e: Env)
    requires
        m.alert == Some(rule),
        decides(m) is Some,
        agree_on(decides(m)->0.union(lineage(m, column)->0), t, u),
    ensures
        raised_near(raises(m, rule, t, e), raises(m, rule, u, e), only(column)),
{
    hide(is_read);
    hide(module_asks);
    hide(traced);
    hide(of_main);
    lemma_parted(m, column);
    let set = decides(m)->0.union(lineage(m, column)->0);
    agree_alike(m, set, module_asks(m, only(column), false), t, u);
    lemma_decides(m, rule, t, u, e, only(column), false);
}

/// **M6, of `decides` alone**: the alerts are as many, at the same times, with
/// as many rows, and the same events behind each.
pub proof fn decides_is_right(m: Module, rule: Alert, t: Trace, u: Trace, e: Env)
    requires
        m.alert == Some(rule),
        decides(m) matches Some(set) && agree_on(set, t, u),
    ensures
        raised_near(raises(m, rule, t, e), raises(m, rule, u, e), Columns::none()),
{
    hide(is_read);
    hide(module_asks);
    hide(of_main);
    let asks = module_asks(m, Columns::none(), false);
    agree_alike(m, decides(m)->0, asks, t, u);
    lemma_decides(m, rule, t, u, e, Columns::none(), false);
}

} // verus!
