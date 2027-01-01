//! What the keys and the tests of the joins say of the events that they let through.
//!
//! What is proved, of the joins that `joins` writes ([`joined_as`]) where every event has to be
//! there and no input is an entity or the rows of a stage: a join lets an event of its variable
//! beside those before it where each placeholder that they share has one value, the two sides of
//! each equality between them are the same, each `where` that the join was given holds, and
//! the event's time is in the window of the pivot ([`lemma_links_told`]). All the joins together
//! let some events through where that is so of all of them ([`agreed`]), of any two inputs, so the
//! order in which the joins are made says nothing ([`lemma_passes_agreed`]). So the joined rows
//! are the members ([`lemma_linked_rows`]) where `match` has no window; the window of a pivot is
//! in `by_pivot`, blocks and hops are in `by_window`.
//!
//! Ghost only.

use opentide_semantics::env::{Scope, Tuple};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::text::fits;
use opentide_semantics::value::{Record, Text, Value, column, holds, key, one, over, value_at};
use vstd::prelude::*;

use super::beside::{gives_some, lemma_value_in, value_in};
use super::carried::{
    above, carried_row, carries, has_as, lemma_field_gives, lemma_not_above, only_carried,
};
use super::chosen::{all_picks, lemma_picks_named, narrowed, passes_upto};
use super::columns::reads;
use super::fed::{Fed, fed_right, feeds, held_by, lemma_fed_rows, own_of_feds};
use super::fields::Input;
use super::fits::{carried_name, has_own};
use super::joins::{
    among, by_placeholder, columns_of, detections_at, entity_with, events_at, held_in, in_blocks,
    in_windows, input_over, inputs_of, is_column, is_turned, joined_as, keys_said, lets_twice,
    link_on, may_time, names_of_bound, of_pair, of_window, open_name, pivot_of, plan_of,
    reads_as_told, same_columns, same_tests, shares, slides_from, slides_to, tests_said, ties,
};
use super::joint::{
    first_there, lemma_joint_rows, lemma_own_apart, named_apart, of_placeholder, row_of_pick,
    rows_apart, rows_of_picks,
};
use super::matched::matched;
use super::meaning::stages::conditions::may_lack;
use super::meaning::stages::copies::groups_read;
use super::meaning::stages::data::Source;
use super::meaning::stages::events::{Bound, Ctx as MeansCtx, Picks, joined};
use super::meaning::stages::groups::nanos;
use super::meaning::stages::reads::variables;
use super::members::{each_holds, member_of, options_of, row_of_member, stands};
use super::own_rows::lemma_one_once;
use super::page::keeps_case;
use super::paired::{
    Link, decided, every_says, joins, joins_as, joint, key_values, link_tells, link_told, pass,
    spine, vars_of,
};
use super::query::{Events, Pair, Window};
use super::read_rows::{Reads, reads_over, row_is};
use super::sifted::pairs_with;
use super::sliding::{far, in_reach};
use super::{Ctx, Lowering};
use crate::form::{Predicate, Term, Value as _};
use crate::made::{Reads as _, says, says_plan, says_term};
use crate::told::met::between;
use crate::told::rows::within;
use crate::told::second;
use crate::told::{alike, gives, tells, true_when, worth};
use crate::words::JoinKind;
use opentide_semantics::words::Clash;

verus! {

/// The conditions that inputs were given, in the order of their joins.
pub(super) type Chained = Seq<(usize, Vec<Predicate>)>;

/// What the lines about several variables read of the event and copy of each.
pub(super) ghost struct Said {
    /// What the column of a placeholder holds, by the placeholder's place and that of the input
    /// among the joins.
    pub held: spec_fn(int, int, Bound) -> Value,
    /// One side of an equality, the left or not, by the place of the equality.
    pub side: spec_fn(int, bool, Bound) -> Value,
    /// Whether a condition that a join was given holds, by the places of the join and of it.
    pub wheres: spec_fn(int, int, Picks) -> bool,
    /// The time of an event, by the place of its input among the joins.
    pub time: spec_fn(int, Bound) -> int,
}

/// The input at a place among the joins.
pub(super) open spec fn input_at(l: Lowering, chain: Chained, i: int) -> Input {
    l.inputs@[chain[i].0 as int]
}

/// The inputs in the order of the joins.
pub(super) open spec fn inputs_at(l: Lowering, chain: Chained) -> Seq<Input> {
    Seq::new(chain.len(), |i: int| input_at(l, chain, i))
}

/// Whether the lines give a placeholder to an input.
pub(super) open spec fn given_to(l: Lowering, chain: Chained, n: int, i: int) -> bool {
    l.placeholders.entries()[n].1.by@.contains_key(chain[i].0)
}

/// The column of a placeholder.
pub(super) open spec fn mark(l: Lowering, n: int) -> Text {
    "$ph."@ + l.placeholders.entries()[n].0@
}

/// Whether an input is the first of the joins that has a placeholder.
pub(super) open spec fn is_first(l: Lowering, chain: Chained, n: int, k: int) -> bool {
    &&& 0 <= k < chain.len()
    &&& given_to(l, chain, n, k)
    &&& forall|m: int| 0 <= m < k ==> !#[trigger] given_to(l, chain, n, m)
}

/// Whether two values are one key of a join.
pub(super) open spec fn agree(a: Value, b: Value) -> bool {
    key(a) == key(b)
}

/// Whether an equality is between the inputs at two places.
pub(super) open spec fn at_places(pair: Pair, chain: Chained, a: int, b: int) -> bool {
    &&& 0 <= a < chain.len()
    &&& 0 <= b < chain.len()
    &&& a != b
    &&& pair.left == chain[a].0
    &&& pair.right == chain[b].0
}

/// Whether the time of an event is in the window of the pivot's.
pub(super) open spec fn in_window(
    l: Lowering,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
    k: int,
    i: int,
    p: Picks,
) -> bool {
    window matches Some(of) ==> (pivot_of(of.kind) == Some(chain[k].0) && events_at(
        l,
        chain[i].0 as int,
    ) ==> in_reach(
        w.env,
        (x.time)(k, p[vars[k]]),
        (x.time)(i, p[vars[i]]),
        nanos(of.seconds as int),
        of.kind is After,
        open_name(l, "window_edges"@),
    ))
}

/// Whether an event has the placeholders and the equalities that it shares with those before it.
pub(super) open spec fn keys_agree(
    l: Lowering,
    events: Events,
    chain: Chained,
    vars: Seq<Text>,
    x: Said,
    i: int,
    p: Picks,
) -> bool {
    &&& forall|n: int, k: int|
        0 <= n < l.placeholders.entries().len() && k < i && #[trigger] is_first(l, chain, n, k)
            && given_to(l, chain, n, i) ==> agree(
            (x.held)(n, k, p[vars[k]]),
            (x.held)(n, i, p[vars[i]]),
        )
    &&& forall|m: int, a: int, b: int|
        0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, a, b) && (a
            < i && b == i || a == i && b < i) ==> agree(
            (x.side)(m, true, p[vars[a]]),
            (x.side)(m, false, p[vars[b]]),
        )
}

/// Whether the conditions hold that its join was given, and its time is in the window.
pub(super) open spec fn tests_hold(
    l: Lowering,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
    i: int,
    p: Picks,
) -> bool {
    &&& forall|g: int| 0 <= g < chain[i].1@.len() ==> #[trigger] (x.wheres)(i, g, p)
    &&& forall|k: int| 0 <= k < i ==> #[trigger] in_window(l, window, chain, vars, w, x, k, i, p)
}

/// Whether the event of an input may stand beside those before it.
pub(super) open spec fn may_join(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
) -> spec_fn(int, Picks) -> bool {
    |i: int, p: Picks|
        0 < i < chain.len() ==> keys_agree(l, events, chain, vars, x, i, p) && tests_hold(
            l,
            window,
            chain,
            vars,
            w,
            x,
            i,
            p,
        )
}

/// Whether some events, one of each variable, may stand together: every input that has a
/// placeholder has one value of it, the sides of each equality are the same, each condition that
/// a join was given holds of the events so far, and each time is in the window of the pivot's.
pub(super) open spec fn agreed(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    x: Said,
    p: Picks,
) -> bool {
    let len = chain.len() as int;
    &&& forall|n: int, a: int, b: int|
        0 <= n < l.placeholders.entries().len() && 0 <= a < len && 0 <= b < len
            && #[trigger] given_to(l, chain, n, a) && #[trigger] given_to(l, chain, n, b) ==> agree(
            (x.held)(n, a, p[vars[a]]),
            (x.held)(n, b, p[vars[b]]),
        )
    &&& forall|m: int, a: int, b: int|
        0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, a, b)
            ==> agree((x.side)(m, true, p[vars[a]]), (x.side)(m, false, p[vars[b]]))
    &&& forall|i: int, g: int|
        0 < i < len && 0 <= g < chain[i].1@.len() ==> #[trigger] (x.wheres)(
            i,
            g,
            narrowed(p, vars, i + 1),
        )
    &&& forall|k: int, i: int|
        0 <= k < len && 0 <= i < len && k != i ==> #[trigger] in_window(
            l,
            window,
            chain,
            vars,
            w,
            x,
            k,
            i,
            p,
        )
}

// ---- What the rows have
/// Whether a row has the columns of an input as another has them.
pub(super) open spec fn shows(input: Input, t: Record, u: Record) -> bool {
    forall|name: Text| #[trigger]
        holds(t, above(input, name)) == holds(u, above(input, name)) && value_at(
            t,
            above(input, name),
        ) == value_at(u, above(input, name))
}

/// Whether the column of each placeholder has on the rows of an input what the placeholder
/// holds there, some value, and on those of an input without it none.
pub(super) open spec fn held_told(
    l: Lowering,
    chain: Chained,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
) -> bool {
    forall|n: int, i: int, u: Tuple, b: Bound|
        #![trigger own(i, u, b), mark(l, n)]
        0 <= n < l.placeholders.entries().len() && 0 <= i < chain.len() && own(i, u, b)
            ==> if given_to(l, chain, n, i) {
            value_at(u.row, mark(l, n)) == one((x.held)(n, i, b)) && !(one(
                (x.held)(n, i, b),
            ) is Missing)
        } else {
            value_at(u.row, mark(l, n)) is Missing
        }
}

/// Whether each side of an equality is worth its value on a row with the columns of its input.
pub(super) open spec fn sides_told(
    l: Lowering,
    events: Events,
    chain: Chained,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
) -> bool {
    forall|m: int, k: int, t: Record, u: Tuple, b: Bound|
        #![trigger events.pairs@[m], own(k, u, b), shows(input_at(l, chain, k), t, u.row)]
        0 <= m < events.pairs@.len() && 0 <= k < chain.len() && own(k, u, b) && shows(
            input_at(l, chain, k),
            t,
            u.row,
        ) ==> {
            let pair = events.pairs@[m];
            &&& pair.left == chain[k].0 ==> worth(
                w,
                pair.terms.0,
                Scope { row: t, ..s },
                (x.side)(m, true, b),
            )
            &&& pair.right == chain[k].0 ==> worth(
                w,
                pair.terms.1,
                Scope { row: t, ..s },
                (x.side)(m, false, b),
            )
        }
}

/// Whether the conditions that the joins were given are true where they hold of the events.
pub(super) open spec fn wheres_told(
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
) -> bool {
    forall|i: int, g: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars, own, i)(t, p), own(i, u, b), chain[i].1@[g]]
        0 < i < chain.len() && 0 <= g < chain[i].1@.len() && joint(vars, own, i)(t, p) && own(
            i,
            u,
            b,
        ) ==> true_when(
            w,
            chain[i].1@[g],
            between(s, t.row, u.row),
            (x.wheres)(i, g, p.insert(vars[i], b)),
        )
}

/// Whether the rows of events have the time that they have, where a pivot asks for it.
pub(super) open spec fn times_told(
    l: Lowering,
    window: Option<Window>,
    chain: Chained,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
) -> bool {
    window matches Some(of) ==> (pivot_of(of.kind) is Some ==> {
        &&& 0 < of.seconds && nanos(of.seconds as int) <= i64::MAX
        &&& forall|i: int, u: Tuple, b: Bound|
            0 <= i < chain.len() && events_at(l, chain[i].0 as int) && #[trigger] own(i, u, b)
                ==> value_at(u.row, above(input_at(l, chain, i), "$time"@)) == Value::Time(
                (x.time)(i, b),
            ) && fits(far((x.time)(i, b), nanos(of.seconds as int), of.kind is After))
    })
}

/// Whether the rows of events are all in the window that starts at a time, where it is one of
/// blocks or hops, whose start is a column of each row.
pub(super) open spec fn starts_told(
    l: Lowering,
    window: Option<Window>,
    chain: Chained,
    own: spec_fn(int, Tuple, Bound) -> bool,
    start: Value,
) -> bool {
    window matches Some(of) ==> (in_blocks(of) ==> !(start is Missing) && forall|
        i: int,
        u: Tuple,
        b: Bound,
    |
        0 <= i < chain.len() && events_at(l, chain[i].0 as int) && #[trigger] own(i, u, b)
            ==> value_at(u.row, above(input_at(l, chain, i), "$ws"@)) == start)
}

/// Whether no input is an entity or the rows of a stage: each is events, detections or a table.
pub(super) open spec fn plain_inputs(l: Lowering) -> bool {
    forall|i: int|
        0 <= i < l.inputs@.len() ==> events_at(l, i) || (#[trigger] l.inputs@[i]).source is Table
}

/// Whether each input that has a placeholder has it by a condition of its own.
pub(super) open spec fn given_apart(l: Lowering) -> bool {
    forall|n: int, a: usize, b: usize|
        #![trigger l.placeholders.entries()[n].1.by@[a], l.placeholders.entries()[n].1.by@[b]]
        0 <= n < l.placeholders.entries().len() && a != b
            && l.placeholders.entries()[n].1.by@.contains_key(a)
            && l.placeholders.entries()[n].1.by@.contains_key(b)
            ==> l.placeholders.entries()[n].1.by@[a] != l.placeholders.entries()[n].1.by@[b]
}

/// Whether the pivot of a window is the first of the joins, and an event.
pub(super) open spec fn pivot_first(l: Lowering, window: Option<Window>, chain: Chained) -> bool {
    window matches Some(of) ==> (pivot_of(of.kind) matches Some(p) ==> chain[0].0 == p && events_at(
        l,
        p as int,
    ))
}

/// What is asked of the inputs and of their rows.
pub(super) open spec fn all_told(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
) -> bool {
    &&& l.inputs@.len() > 1
    &&& chain.len() > 0
    &&& forall|i: int| 0 <= i < chain.len() ==> (#[trigger] chain[i]).0 < l.inputs@.len()
    &&& forall|a: int, b: int|
        0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
        #[trigger] chain[b]).0
    &&& vars.len() == chain.len()
    &&& vars.no_duplicates()
    &&& plain_inputs(l)
    &&& given_apart(l)
    &&& pivot_first(l, window, chain)
    &&& window is Some ==> forall|i: int|
        0 <= i < chain.len() ==> !detections_at(l, (#[trigger] chain[i]).0 as int)
    &&& l.profile.says().language == "yaral"@
    &&& !second(w.env, "yaral:same_event"@)
    &&& keeps_case(l, w)
    &&& named_apart(inputs_at(l, chain))
    &&& rows_apart(inputs_at(l, chain), own)
    &&& held_told(l, chain, own, x)
    &&& sides_told(l, events, chain, w, s, own, x)
    &&& wheres_told(chain, vars, w, s, own, x)
    &&& times_told(l, window, chain, own, x)
}

// ---- What a plan that is read says of its keys and tests
/// Whether the definition reads a term.
pub(super) open spec fn term_read(of: Term) -> bool {
    exists|x: means::Term| #[trigger] says_term(of.formal(), x)
}

/// Whether the definition reads a test.
pub(super) open spec fn test_read(of: Predicate) -> bool {
    exists|q: means::Predicate| #[trigger] says(of.formal(), q)
}

/// Whether it reads each key and test of a join.
pub(super) open spec fn link_read(link: Link) -> bool {
    &&& forall|k: int|
        0 <= k < link.keys.len() ==> term_read((#[trigger] link.keys[k]).0) && term_read(
            link.keys[k].1,
        )
    &&& forall|k: int| 0 <= k < link.tests.len() ==> test_read(#[trigger] link.tests[k])
}

/// Fewer rows for the same events are rows of the same picks.
proof fn lemma_joint_less(
    vars: Seq<Text>,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
    p: Picks,
)
    requires
        forall|i: int, u: Tuple, b: Bound| #[trigger] own(i, u, b) ==> all(i, u, b),
        joint(vars, own, n)(t, p),
    ensures
        joint(vars, all, n)(t, p),
    decreases n,
{
    if n <= 1 {
        let b = choose|b: Bound| #[trigger]
            own(0, t, b) && p == Map::<Text, Bound>::empty().insert(vars[0], b);
        assert(all(0, t, b));
    } else {
        let ones = |u: Tuple, b: Bound| own(n - 1, u, b);
        let more = |u: Tuple, b: Bound| all(n - 1, u, b);
        let (left, var) = (joint(vars, own, n - 1), vars[n - 1]);
        assert(super::paired::joined_row(left, ones, var)(t, p));
        let (a, q, u, b) = choose|a: Tuple, q: Picks, u: Tuple, b: Bound|
            t == #[trigger] crate::told::met::as_one(a, u, Clash::Left) && p == #[trigger] q.insert(
                var,
                b,
            ) && left(a, q) && ones(u, b);
        lemma_joint_less(vars, all, own, n - 1, a, q);
        assert(own(n - 1, u, b));
        assert(more(u, b));
        assert(super::paired::joined_row(joint(vars, all, n - 1), more, var)(t, p));
    }
}

/// What is told of some rows is told of fewer.
pub(super) proof fn lemma_told_less(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    all: spec_fn(int, Tuple, Bound) -> bool,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
)
    requires
        all_told(l, events, window, chain, vars, w, s, all, x),
        forall|i: int, u: Tuple, b: Bound| #[trigger] own(i, u, b) ==> all(i, u, b),
    ensures
        all_told(l, events, window, chain, vars, w, s, own, x),
{
    assert forall|i: int, g: int, t: Tuple, p: Picks, u: Tuple, b: Bound|
        #![trigger joint(vars, own, i)(t, p), own(i, u, b), chain[i].1@[g]]
        0 < i < chain.len() && 0 <= g < chain[i].1@.len() && joint(vars, own, i)(t, p) && own(
            i,
            u,
            b,
        ) implies true_when(
        w,
        chain[i].1@[g],
        between(s, t.row, u.row),
        (x.wheres)(i, g, p.insert(vars[i], b)),
    ) by {
        lemma_joint_less(vars, all, own, i, t, p);
        assert(all(i, u, b));
    }
    assert(rows_apart(inputs_at(l, chain), own)) by {
        let inputs = inputs_at(l, chain);
        assert forall|i: int, u: Tuple, b: Bound, name: Text|
            #![trigger own(i, u, b), holds(u.row, name)]
            0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) implies of_placeholder(name)
            || exists|of: Text| name == #[trigger] above(inputs[i], of) by {
            assert(all(i, u, b));
        }
    }
    assert(held_told(l, chain, own, x));
    assert(sides_told(l, events, chain, w, s, own, x)) by {
        assert forall|m: int, k: int, t: Record, u: Tuple, b: Bound|
            #![trigger events.pairs@[m], own(k, u, b), shows(input_at(l, chain, k), t, u.row)]
            0 <= m < events.pairs@.len() && 0 <= k < chain.len() && own(k, u, b) && shows(
                input_at(l, chain, k),
                t,
                u.row,
            ) implies {
            let pair = events.pairs@[m];
            &&& pair.left == chain[k].0 ==> worth(
                w,
                pair.terms.0,
                Scope { row: t, ..s },
                (x.side)(m, true, b),
            )
            &&& pair.right == chain[k].0 ==> worth(
                w,
                pair.terms.1,
                Scope { row: t, ..s },
                (x.side)(m, false, b),
            )
        } by {
            assert(all(k, u, b));
        }
    }
}

/// The keys and tests of a join that is read are read.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_link_read(
    j: formal::Json,
    p: means::Plan,
    kind: JoinKind,
    m: formal::Json,
    link: Link,
)
    requires
        joins(j, kind, m, link.plan, link.keys, link.tests),
        says_plan(j, p),
    ensures
        link_read(link),
        p is Join,
        says_plan(m, *p->Join_left),
{
    assert(joins_as(p, kind, m, link.plan, link.keys, link.tests));
    let on = p->Join_on;
    assert forall|k: int| 0 <= k < link.keys.len() implies term_read((#[trigger] link.keys[k]).0)
        && term_read(link.keys[k].1) by {
        assert(says_term(link.keys[k].0.formal(), on[k].0));
        assert(says_term(link.keys[k].1.formal(), on[k].1));
    }
    assert forall|k: int| 0 <= k < link.tests.len() implies test_read(#[trigger] link.tests[k]) by {
        let q = p->Join_condition->0;
        assert(every_says(link.tests, q));
        if link.tests.len() == 1 {
            assert(says(link.tests[k].formal(), q));
        } else {
            assert(says(link.tests[k].formal(), q->All_0[k]));
        }
    }
}

/// The same of each of several joins.
pub(super) proof fn lemma_links_read(j: formal::Json, p: means::Plan, links: Seq<Link>, n: int)
    requires
        1 <= n <= links.len(),
        spine(j, links, n),
        says_plan(j, p),
    ensures
        forall|i: int| 0 < i < n ==> link_read(#[trigger] links[i]),
    decreases n,
{
    if n > 1 {
        let link = links[n - 1];
        let m = choose|m: formal::Json| #[trigger]
            joins(j, JoinKind::Inner, m, link.plan, link.keys, link.tests) && spine(
                m,
                links,
                n - 1,
            );
        lemma_link_read(j, p, JoinKind::Inner, m, link);
        lemma_links_read(m, *p->Join_left, links, n - 1);
    }
}

/// The value of a term that is read is the one that it is worth.
pub(super) proof fn lemma_worth_is(w: World, of: Term, s: Scope, v: Value)
    requires
        term_read(of),
        worth(w, of, s, v),
    ensures
        value_in(w, of, s) == v,
        gives_some(w, of, s),
{
    let x = choose|x: means::Term| #[trigger] says_term(of.formal(), x);
    lemma_value_in(w, of, x, s, s, v);
}

/// A test that is read is not told two things.
proof fn lemma_true_is(w: World, of: Predicate, s: Scope, h: bool)
    requires
        test_read(of),
        true_when(w, of, s, true),
        true_when(w, of, s, h),
    ensures
        h,
{
    let q = choose|q: means::Predicate| #[trigger] says(of.formal(), q);
    assert(tells(w, q, s, true) && tells(w, q, s, h));
    reveal(tells);
    assert(alike(s, s));
}

/// The column of one side of a join.
proof fn lemma_side_gives(w: World, of: Term, name: Text, side: Text, s: Scope)
    requires
        reads(of, means::Term::Field(name, Some(side))),
        s.of.contains_key(side),
    ensures
        worth(w, of, s, one(column(Value::Map(s.of[side]), name))),
{
    let v = one(column(Value::Map(s.of[side]), name));
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        s,
        v,
    ) by {
        reveal(gives);
        broadcast use opentide_semantics::spelled::lemma_field;

    }
}

/// A column that a row has.
pub(super) proof fn lemma_column_at(r: Record, name: Text)
    requires
        !(value_at(r, name) is Missing),
    ensures
        column(Value::Map(r), name) == value_at(r, name),
{
    reveal(column);
}

// ---- The rows of the events so far
/// The first of the joins that has a placeholder, where one has.
proof fn lemma_first(l: Lowering, chain: Chained, n: int, k: int) -> (first: int)
    requires
        0 <= k < chain.len(),
        given_to(l, chain, n, k),
    ensures
        0 <= first <= k,
        is_first(l, chain, n, first),
    decreases k,
{
    if exists|m: int| 0 <= m < k && #[trigger] given_to(l, chain, n, m) {
        let m = choose|m: int| 0 <= m < k && #[trigger] given_to(l, chain, n, m);
        lemma_first(l, chain, n, m)
    } else {
        k
    }
}

/// The first of some rows that has a placeholder's column is that of the first input that has
/// the placeholder.
proof fn lemma_first_there(
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    rows: Seq<Tuple>,
    p: Picks,
    n: int,
)
    requires
        0 <= n < l.placeholders.entries().len(),
        rows.len() <= chain.len(),
        rows_of_picks(vars, own, rows, p),
        held_told(l, chain, own, x),
    ensures
        forall|k: int| #[trigger]
            is_first(l, chain, n, k) && k < rows.len() ==> first_there(rows, mark(l, n)) == one(
                (x.held)(n, k, p[vars[k]]),
            ) && !(first_there(rows, mark(l, n)) is Missing),
        (forall|k: int| 0 <= k < rows.len() ==> !#[trigger] given_to(l, chain, n, k))
            ==> first_there(rows, mark(l, n)) is Missing,
    decreases rows.len(),
{
    if rows.len() > 0 {
        let less = rows.drop_last();
        let last = rows.len() - 1;
        assert forall|i: int| 0 <= i < less.len() implies #[trigger] row_of_pick(
            vars,
            own,
            less,
            p,
            i,
        ) by {
            assert(row_of_pick(vars, own, rows, p, i));
            assert(less[i] == rows[i]);
        }
        lemma_first_there(l, chain, vars, own, x, less, p, n);
        assert(row_of_pick(vars, own, rows, p, last));
        assert(own(last, rows[last], p[vars[last]]));
        let name = mark(l, n);
        assert forall|k: int| #[trigger]
            is_first(l, chain, n, k) && k < rows.len() implies first_there(rows, mark(l, n)) == one(
            (x.held)(n, k, p[vars[k]]),
        ) && !(first_there(rows, mark(l, n)) is Missing) by {
            if k == last {
                assert forall|m: int| 0 <= m < less.len() implies !#[trigger] given_to(
                    l,
                    chain,
                    n,
                    m,
                ) by {}
            }
        }
        if forall|k: int| 0 <= k < rows.len() ==> !#[trigger] given_to(l, chain, n, k) {
            assert(!given_to(l, chain, n, last));
        }
    }
}

/// What the row of some picks has: the columns of each input as that input's row has them, and
/// the placeholders of the first that has them.
pub(super) proof fn lemma_left(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
) -> (rows: Seq<Tuple>)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        joint(vars, own, i)(t, p),
    ensures
        rows.len() == i,
        forall|k: int|
            0 <= k < i ==> own(k, #[trigger] rows[k], p[vars[k]]) && shows(
                input_at(l, chain, k),
                t.row,
                rows[k].row,
            ) && p.dom().contains(vars[k]),
        forall|n: int, k: int|
            0 <= n < l.placeholders.entries().len() && #[trigger] is_first(l, chain, n, k) && k < i
                ==> value_at(t.row, mark(l, n)) == one((x.held)(n, k, p[vars[k]])) && !(value_at(
                t.row,
                mark(l, n),
            ) is Missing),
{
    let inputs = inputs_at(l, chain);
    let rows = lemma_joint_rows(inputs, vars, own, i, t, p);
    assert forall|k: int| 0 <= k < i implies own(k, #[trigger] rows[k], p[vars[k]]) && shows(
        input_at(l, chain, k),
        t.row,
        rows[k].row,
    ) && p.dom().contains(vars[k]) by {
        assert(row_of_pick(vars, own, rows, p, k));
        assert(inputs[k] == input_at(l, chain, k));
        assert forall|name: Text| #[trigger]
            holds(t.row, above(input_at(l, chain, k), name)) == holds(
                rows[k].row,
                above(input_at(l, chain, k), name),
            ) && value_at(t.row, above(input_at(l, chain, k), name)) == value_at(
                rows[k].row,
                above(input_at(l, chain, k), name),
            ) by {
            assert(above(inputs[k], name) == above(input_at(l, chain, k), name));
        }
    }
    assert forall|n: int, k: int|
        0 <= n < l.placeholders.entries().len() && #[trigger] is_first(l, chain, n, k) && k
            < i implies value_at(t.row, mark(l, n)) == one((x.held)(n, k, p[vars[k]])) && !(
    value_at(t.row, mark(l, n)) is Missing) by {
        lemma_first_there(l, chain, vars, own, x, rows, p, n);
        let name = mark(l, n);
        assert("$ph."@ =~= name.subrange(0, "$ph."@.len() as int));
        assert(super::joint::of_placeholder(name));
    }
    rows
}

/// What is asked of a row on the left of a join: it shows a row of each of the first inputs, and
/// has the placeholders of the first of them that has each.
pub(super) open spec fn shows_left(
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    rows: Seq<Tuple>,
) -> bool {
    &&& rows.len() == i
    &&& forall|k: int|
        0 <= k < i ==> own(k, #[trigger] rows[k], p[vars[k]]) && shows(
            input_at(l, chain, k),
            t.row,
            rows[k].row,
        ) && p.dom().contains(vars[k])
    &&& forall|n: int, k: int|
        0 <= n < l.placeholders.entries().len() && #[trigger] is_first(l, chain, n, k) && k < i
            ==> value_at(t.row, mark(l, n)) == one((x.held)(n, k, p[vars[k]])) && !(value_at(
            t.row,
            mark(l, n),
        ) is Missing)
}

/// Whether a row is so of some rows: that of some picks is ([`lemma_left`]), and so is one with
/// the columns of other inputs beside them.
pub(super) open spec fn stands_left(
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
) -> bool {
    exists|rows: Seq<Tuple>| #[trigger] shows_left(l, chain, vars, own, x, i, t, p, rows)
}

/// The rows that it shows.
proof fn lemma_stood(
    l: Lowering,
    chain: Chained,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
) -> (rows: Seq<Tuple>)
    requires
        stands_left(l, chain, vars, own, x, i, t, p),
    ensures
        shows_left(l, chain, vars, own, x, i, t, p, rows),
{
    choose|rows: Seq<Tuple>| #[trigger] shows_left(l, chain, vars, own, x, i, t, p, rows)
}

/// The row of some picks is so.
pub(super) proof fn lemma_picks_stand(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        joint(vars, own, i)(t, p),
    ensures
        stands_left(l, chain, vars, own, x, i, t, p),
{
    let rows = lemma_left(l, events, window, chain, vars, w, s, own, x, i, t, p);
    assert(shows_left(l, chain, vars, own, x, i, t, p, rows));
}

// ---- One join
/// An input shares a placeholder with those before it where one of them has it too.
proof fn lemma_shares(l: Lowering, chain: Chained, n: int, i: int)
    requires
        given_apart(l),
        0 <= n < l.placeholders.entries().len(),
        0 < i < chain.len(),
        forall|a: int, b: int|
            0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
    ensures
        shares(l.placeholders.entries()[n].1, chain[i].0, inputs_of(chain, i)) == (given_to(
            l,
            chain,
            n,
            i,
        ) && exists|k: int| 0 <= k < i && #[trigger] given_to(l, chain, n, k)),
{
    let found = l.placeholders.entries()[n].1;
    let taken = inputs_of(chain, i);
    if shares(found, chain[i].0, taken) {
        let k = choose|k: int|
            0 <= k < taken.len() && found.by@.contains_key(#[trigger] taken[k])
                && found.by@[taken[k]] != found.by@[chain[i].0];
        assert(taken[k] == chain[k].0);
        assert(given_to(l, chain, n, k));
    }
    if given_to(l, chain, n, i) && exists|k: int|
        0 <= k < i && #[trigger] given_to(l, chain, n, k) {
        let k = choose|k: int| 0 <= k < i && #[trigger] given_to(l, chain, n, k);
        assert(taken[k] == chain[k].0);
        assert(l.placeholders.entries()[n].1.by@[chain[k].0]
            != l.placeholders.entries()[n].1.by@[chain[i].0]);
    }
}

/// The key of a placeholder is what it holds on each side.
proof fn lemma_held_key(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    key: (Term, Term),
    n: int,
    k: int,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        own(i, u, b),
        0 <= n < l.placeholders.entries().len(),
        is_first(l, chain, n, k),
        k < i,
        given_to(l, chain, n, i),
        is_column(l, l.placeholders.entries()[n].0@, key),
        term_read(key.0),
        term_read(key.1),
    ensures
        value_in(w, key.0, Scope { row: t.row, ..s }) == one((x.held)(n, k, p[vars[k]])),
        value_in(w, key.1, Scope { row: u.row, ..s }) == one((x.held)(n, i, b)),
{
    let rows = lemma_stood(l, chain, vars, own, x, i, t, p);
    let name = l.placeholders.entries()[n].0@;
    let (a, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    assert(mark(l, n) == "$ph."@ + name);
    lemma_column_at(t.row, mark(l, n));
    lemma_column_at(u.row, mark(l, n));
    lemma_one_once((x.held)(n, k, p[vars[k]]));
    lemma_one_once((x.held)(n, i, b));
    assert(worth(w, key.0, a, held_in(w, a, name)));
    assert(worth(w, key.1, z, held_in(w, z, name)));
    lemma_worth_is(w, key.0, a, held_in(w, a, name));
    lemma_worth_is(w, key.1, z, held_in(w, z, name));
}

/// The places of the two inputs of an equality that a join tests.
proof fn lemma_places(chain: Chained, pair: Pair, i: int) -> (at: (int, int))
    requires
        0 < i < chain.len(),
        forall|a: int, b: int|
            0 <= a < chain.len() && 0 <= b < chain.len() && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
        ties(pair, chain[i].0, inputs_of(chain, i)),
    ensures
        at_places(pair, chain, at.0, at.1),
        at.0 < i && at.1 == i || at.0 == i && at.1 < i,
        (at.1 == i) == (pair.right == chain[i].0 && inputs_of(chain, i).contains(pair.left)),
{
    let taken = inputs_of(chain, i);
    if pair.right == chain[i].0 && taken.contains(pair.left) {
        let k = choose|k: int| 0 <= k < taken.len() && taken[k] == pair.left;
        assert(chain[k].0 == pair.left);
        (k, i)
    } else {
        let k = choose|k: int| 0 <= k < taken.len() && taken[k] == pair.right;
        assert(chain[k].0 == pair.right);
        (i, k)
    }
}

/// The key of an equality is each of its sides, on the side of its input.
proof fn lemma_side_key(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    key: (Term, Term),
    m: int,
) -> (at: (int, int))
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        own(i, u, b),
        0 <= m < events.pairs@.len(),
        ties(events.pairs@[m], chain[i].0, inputs_of(chain, i)),
        is_turned(events.pairs@[m], chain[i].0, inputs_of(chain, i), key),
    ensures
        at_places(events.pairs@[m], chain, at.0, at.1),
        at.0 < i && at.1 == i || at.0 == i && at.1 < i,
        ({
            let (c, d) = if at.1 == i {
                ((x.side)(m, true, p[vars[at.0]]), (x.side)(m, false, b))
            } else {
                ((x.side)(m, false, p[vars[at.1]]), (x.side)(m, true, b))
            };
            &&& worth(w, key.0, Scope { row: t.row, ..s }, c)
            &&& worth(w, key.1, Scope { row: u.row, ..s }, d)
            &&& term_read(key.0) ==> value_in(w, key.0, Scope { row: t.row, ..s }) == c
            &&& term_read(key.1) ==> value_in(w, key.1, Scope { row: u.row, ..s }) == d
        }),
{
    let rows = lemma_stood(l, chain, vars, own, x, i, t, p);
    let pair = events.pairs@[m];
    let at = lemma_places(chain, pair, i);
    let k = if at.1 == i {
        at.0
    } else {
        at.1
    };
    let (a, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    assert(own(k, rows[k], p[vars[k]]) && shows(input_at(l, chain, k), t.row, rows[k].row));
    assert(shows(input_at(l, chain, i), u.row, u.row));
    let (c, d) = if at.1 == i {
        ((x.side)(m, true, p[vars[k]]), (x.side)(m, false, b))
    } else {
        ((x.side)(m, false, p[vars[k]]), (x.side)(m, true, b))
    };
    assert(worth(w, key.0, a, c));
    assert(worth(w, key.1, z, d));
    if term_read(key.0) {
        lemma_worth_is(w, key.0, a, c);
    }
    if term_read(key.1) {
        lemma_worth_is(w, key.1, z, d);
    }
    at
}

/// The column of an input above it.
pub(super) proof fn lemma_carried_name(l: Lowering, input: int, name: Text)
    requires
        0 <= input < l.inputs@.len(),
        l.inputs@.len() > 1,
        name == "$ws"@ || name == "$time"@,
    ensures
        carried_name(l, input, name) == above(l.inputs@[input], name),
{
    reveal_strlit("$ph.");
    reveal_strlit("$ws");
    reveal_strlit("$time");
    if "$ph."@.is_prefix_of(name) {
        assert(name.subrange(0, "$ph."@.len() as int)[1] == name[1]);
        assert(name[1] == 'p');
    }
}

/// The key of a window is its start on each side.
proof fn lemma_window_key(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    start: Value,
    key: (Term, Term),
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        starts_told(l, window, chain, own, start),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        own(i, u, b),
        window matches Some(of) && in_blocks(of),
        of_window(l, chain[i].0, inputs_of(chain, i), key),
        term_read(key.0),
        term_read(key.1),
    ensures
        value_in(w, key.0, Scope { row: t.row, ..s }) == one(start),
        value_in(w, key.1, Scope { row: u.row, ..s }) == one(start),
{
    let rows = lemma_stood(l, chain, vars, own, x, i, t, p);
    let taken = inputs_of(chain, i);
    let k = choose|k: int|
        0 <= k < taken.len() && may_time(l, (#[trigger] taken[k]) as int) && (forall|m: int|
            0 <= m < k ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
            key.0,
            super::fits::read_term(l, taken[k] as int, "$ws"@, Ctx::Above),
        ) && reads(key.1, super::fits::read_term(l, chain[i].0 as int, "$ws"@, Ctx::Above));
    assert(taken[k] == chain[k].0);
    let (c, d) = (chain[k].0 as int, chain[i].0 as int);
    assert(events_at(l, c) && events_at(l, d)) by {
        assert(l.inputs@[c].source is Table || events_at(l, c));
        assert(l.inputs@[d].source is Table || events_at(l, d));
    }
    lemma_carried_name(l, c, "$ws"@);
    lemma_carried_name(l, d, "$ws"@);
    let (a, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    let (e, f) = (above(input_at(l, chain, k), "$ws"@), above(input_at(l, chain, i), "$ws"@));
    assert(own(k, rows[k], p[vars[k]]) && shows(input_at(l, chain, k), t.row, rows[k].row));
    assert(value_at(t.row, e) == start && value_at(u.row, f) == start);
    lemma_column_at(t.row, e);
    lemma_column_at(u.row, f);
    lemma_field_gives(w, key.0, e, a);
    lemma_field_gives(w, key.1, f, z);
    lemma_worth_is(w, key.0, a, one(start));
    lemma_worth_is(w, key.1, z, one(start));
}

/// The keys of a join are the same where the events agree.
#[verifier::spinoff_prover]
proof fn lemma_keys_where(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    start: Value,
    keys: Seq<(Term, Term)>,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        starts_told(l, window, chain, own, start),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        own(i, u, b),
        keys_said(l, events, window, chain[i].0, inputs_of(chain, i), keys),
        forall|k: int|
            0 <= k < keys.len() ==> term_read((#[trigger] keys[k]).0) && term_read(keys[k].1),
    ensures
        (as_keys(key_values(w, keys, true, t.row, s)) == as_keys(
            key_values(w, keys, false, u.row, s),
        )) == keys_agree(l, events, chain, vars, x, i, p.insert(vars[i], b)),
{
    let q = p.insert(vars[i], b);
    let taken = inputs_of(chain, i);
    let (a, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    let (left, right) = (key_values(w, keys, true, t.row, s), key_values(w, keys, false, u.row, s));
    assert forall|k: int| 0 <= k < i implies q[#[trigger] vars[k]] == p[vars[k]] by {
        assert(vars[k] != vars[i]);
    }
    assert forall|j: int| 0 <= j < keys.len() implies left[j] == value_in(
        w,
        (#[trigger] keys[j]).0,
        a,
    ) && right[j] == value_in(w, keys[j].1, z) by {}
    if as_keys(left) == as_keys(right) {
        assert forall|j: int| 0 <= j < keys.len() implies agree(
            value_in(w, (#[trigger] keys[j]).0, a),
            value_in(w, keys[j].1, z),
        ) by {
            assert(as_keys(left)[j] == as_keys(right)[j]);
        }
        assert forall|n: int, k: int|
            0 <= n < l.placeholders.entries().len() && k < i && #[trigger] is_first(l, chain, n, k)
                && given_to(l, chain, n, i) implies agree(
            (x.held)(n, k, q[vars[k]]),
            (x.held)(n, i, q[vars[i]]),
        ) by {
            lemma_shares(l, chain, n, i);
            assert(shares((l.placeholders.entries()[n]).1, chain[i].0, taken));
            let j = choose|j: int|
                0 <= j < keys.len() && is_column(
                    l,
                    l.placeholders.entries()[n].0@,
                    #[trigger] keys[j],
                );
            lemma_held_key(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                keys[j],
                n,
                k,
            );
            opentide_semantics::value::lemma_one_is_the_same_key((x.held)(n, k, p[vars[k]]));
            opentide_semantics::value::lemma_one_is_the_same_key((x.held)(n, i, b));
        }
        assert forall|m: int, c: int, d: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(events.pairs@[m], chain, c, d) && (
            c < i && d == i || c == i && d < i) implies agree(
            (x.side)(m, true, q[vars[c]]),
            (x.side)(m, false, q[vars[d]]),
        ) by {
            let k = if d == i {
                c
            } else {
                d
            };
            assert(taken[k] == chain[k].0);
            assert(taken.contains(chain[k].0));
            assert(ties(events.pairs@[m], chain[i].0, taken));
            let j = choose|j: int|
                0 <= j < keys.len() && is_turned(
                    events.pairs@[m],
                    chain[i].0,
                    taken,
                    #[trigger] keys[j],
                );
            let at = lemma_side_key(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                keys[j],
                m,
            );
            assert(at.0 == c && at.1 == d);
        }
    }
    if keys_agree(l, events, chain, vars, x, i, q) {
        assert forall|j: int| 0 <= j < keys.len() implies as_keys(left)[j] == as_keys(right)[j] by {
            let one_key = keys[j];
            if by_placeholder(l, chain[i].0, taken, one_key) {
                let n = choose|n: int|
                    0 <= n < l.placeholders.entries().len() && shares(
                        (#[trigger] l.placeholders.entries()[n]).1,
                        chain[i].0,
                        taken,
                    ) && is_column(l, l.placeholders.entries()[n].0@, one_key);
                lemma_shares(l, chain, n, i);
                let m = choose|m: int| 0 <= m < i && #[trigger] given_to(l, chain, n, m);
                let k = lemma_first(l, chain, n, m);
                lemma_held_key(
                    l,
                    events,
                    window,
                    chain,
                    vars,
                    w,
                    s,
                    own,
                    x,
                    i,
                    t,
                    p,
                    u,
                    b,
                    one_key,
                    n,
                    k,
                );
                assert(agree((x.held)(n, k, q[vars[k]]), (x.held)(n, i, q[vars[i]])));
                opentide_semantics::value::lemma_one_is_the_same_key((x.held)(n, k, p[vars[k]]));
                opentide_semantics::value::lemma_one_is_the_same_key((x.held)(n, i, b));
            } else if of_pair(events, chain[i].0, taken, one_key) {
                let m = choose|m: int|
                    0 <= m < events.pairs@.len() && ties(
                        #[trigger] events.pairs@[m],
                        chain[i].0,
                        taken,
                    ) && is_turned(events.pairs@[m], chain[i].0, taken, one_key);
                let at = lemma_side_key(
                    l,
                    events,
                    window,
                    chain,
                    vars,
                    w,
                    s,
                    own,
                    x,
                    i,
                    t,
                    p,
                    u,
                    b,
                    one_key,
                    m,
                );
                assert(at_places(events.pairs@[m], chain, at.0, at.1));
                assert(agree((x.side)(m, true, q[vars[at.0]]), (x.side)(m, false, q[vars[at.1]])));
            } else {
                lemma_window_key(
                    l,
                    events,
                    window,
                    chain,
                    vars,
                    w,
                    s,
                    own,
                    x,
                    i,
                    t,
                    p,
                    u,
                    b,
                    start,
                    one_key,
                );
            }
        }
        assert(as_keys(left) =~= as_keys(right));
    }
}

/// The test of a sliding window holds where the time is in the window of the pivot's.
proof fn lemma_slid_test(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    test: Predicate,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        own(i, u, b),
        slides_to(l, window, chain[i].0, test),
    ensures
        window matches Some(of) && pivot_of(of.kind) == Some(chain[0].0),
        events_at(l, chain[i].0 as int),
        true_when(
            w,
            test,
            between(s, t.row, u.row),
            in_window(l, window, chain, vars, w, x, 0, i, p.insert(vars[i], b)),
        ),
{
    let rows = lemma_stood(l, chain, vars, own, x, i, t, p);
    let of = window->0;
    let pivot = chain[0].0;
    let right = chain[i].0;
    let ctx = Ctx::Where { right };
    let (c, d) = (pivot as int, right as int);
    assert(events_at(l, d)) by {
        assert(l.inputs@[d].source is Table || events_at(l, d));
    }
    let (pt, tt) = choose|pt: Term, tt: Term| #[trigger]
        super::sliding::slid(
            test,
            pt,
            tt,
            of.seconds as int,
            of.kind is After,
            open_name(l, "window_edges"@),
        ) && reads(pt, super::fits::read_term(l, c, "$time"@, ctx)) && reads(
            tt,
            super::fits::read_term(l, d, "$time"@, ctx),
        );
    lemma_carried_name(l, c, "$time"@);
    lemma_carried_name(l, d, "$time"@);
    let here = between(s, t.row, u.row);
    reveal_strlit("left");
    reveal_strlit("right");
    assert("left"@.len() != "right"@.len());
    assert(here.of["left"@] == t.row && here.of["right"@] == u.row);
    let (e, f) = (above(input_at(l, chain, 0), "$time"@), above(input_at(l, chain, i), "$time"@));
    assert(own(0, rows[0], p[vars[0]]) && shows(input_at(l, chain, 0), t.row, rows[0].row));
    let (from, at) = ((x.time)(0, p[vars[0]]), (x.time)(i, b));
    assert(value_at(t.row, e) == Value::Time(from) && value_at(u.row, f) == Value::Time(at));
    lemma_column_at(t.row, e);
    lemma_column_at(u.row, f);
    lemma_side_gives(w, pt, e, "left"@, here);
    lemma_side_gives(w, tt, f, "right"@, here);
    assert(worth(w, pt, here, Value::Time(from)) && worth(w, tt, here, Value::Time(at)));
    assert(vars[0] != vars[i]);
}

/// The tests of a join are true where what they ask holds.
#[verifier::spinoff_prover]
proof fn lemma_tests_where(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    tests: Seq<Predicate>,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        stands_left(l, chain, vars, own, x, i, t, p),
        chain[i].1@.len() > 0 ==> joint(vars, own, i)(t, p),
        own(i, u, b),
        tests_said(l, window, chain[i].0, inputs_of(chain, i), chain[i].1@, tests),
        forall|k: int| 0 <= k < tests.len() ==> test_read(#[trigger] tests[k]),
    ensures
        forall|k: int|
            0 <= k < tests.len() ==> decided(w, #[trigger] tests[k], between(s, t.row, u.row)),
        (forall|k: int|
            0 <= k < tests.len() ==> true_when(
                w,
                #[trigger] tests[k],
                between(s, t.row, u.row),
                true,
            )) == tests_hold(l, window, chain, vars, w, x, i, p.insert(vars[i], b)),
{
    let q = p.insert(vars[i], b);
    let taken = inputs_of(chain, i);
    let given = chain[i].1@;
    let here = between(s, t.row, u.row);
    let input = chain[i].0;
    let holds_all = tests_hold(l, window, chain, vars, w, x, i, q);
    assert forall|m: int| 0 <= m < taken.len() implies !entity_with(
        l,
        input,
        #[trigger] taken[m],
    ) by {
        assert(taken[m] == chain[m].0);
        assert(l.inputs@[input as int].source is Table || events_at(l, input as int));
        assert(l.inputs@[chain[m].0 as int].source is Table || events_at(l, chain[m].0 as int));
    }
    assert forall|k: int| 0 <= k < tests.len() implies decided(w, #[trigger] tests[k], here) && (
    holds_all ==> true_when(w, tests[k], here, true)) by {
        if among(given, tests[k]) {
            let g = choose|g: int|
                0 <= g < given.len() && (#[trigger] given[g]).formal() == tests[k].formal();
            assert(true_when(w, chain[i].1@[g], here, (x.wheres)(i, g, q)));
            assert(true_when(w, tests[k], here, (x.wheres)(i, g, q)));
        } else if lets_twice(l, tests[k]) {
            assert(open_name(l, "same_event"@) =~= "yaral:same_event"@) by {
                reveal_strlit("yaral");
                reveal_strlit("same_event");
                reveal_strlit("yaral:same_event");
            }
            assert(true_when(w, tests[k], here, true));
        } else {
            assert(slides_to(l, window, input, tests[k]));
            lemma_slid_test(l, events, window, chain, vars, w, s, own, x, i, t, p, u, b, tests[k]);
            assert(true_when(w, tests[k], here, in_window(l, window, chain, vars, w, x, 0, i, q)));
        }
    }
    if forall|k: int| 0 <= k < tests.len() ==> true_when(w, #[trigger] tests[k], here, true) {
        assert forall|g: int| 0 <= g < chain[i].1@.len() implies #[trigger] (x.wheres)(i, g, q) by {
            assert(among(tests, given[g]));
            let k = choose|k: int|
                0 <= k < tests.len() && (#[trigger] tests[k]).formal() == given[g].formal();
            assert(true_when(w, chain[i].1@[g], here, (x.wheres)(i, g, q)));
            assert(true_when(w, tests[k], here, (x.wheres)(i, g, q)));
            lemma_true_is(w, tests[k], here, (x.wheres)(i, g, q));
        }
        assert forall|k: int| 0 <= k < i implies #[trigger] in_window(
            l,
            window,
            chain,
            vars,
            w,
            x,
            k,
            i,
            q,
        ) by {
            if window is Some && pivot_of(window->0.kind) == Some(chain[k].0) && events_at(
                l,
                input as int,
            ) {
                assert(k == 0) by {
                    assert(chain[0].0 == chain[k].0);
                }
                let n = choose|n: int|
                    0 <= n < tests.len() && slides_to(l, window, input, #[trigger] tests[n]);
                lemma_slid_test(
                    l,
                    events,
                    window,
                    chain,
                    vars,
                    w,
                    s,
                    own,
                    x,
                    i,
                    t,
                    p,
                    u,
                    b,
                    tests[n],
                );
                lemma_true_is(w, tests[n], here, in_window(l, window, chain, vars, w, x, 0, i, q));
            }
        }
    }
}

/// Each side of a key has some value on its side.
proof fn lemma_keys_give(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    t: Tuple,
    p: Picks,
    u: Tuple,
    b: Bound,
    keys: Seq<(Term, Term)>,
    k: int,
    left: bool,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        if left {
            stands_left(l, chain, vars, own, x, i, t, p)
        } else {
            own(i, u, b)
        },
        keys_said(l, events, window, chain[i].0, inputs_of(chain, i), keys),
        0 <= k < keys.len(),
    ensures
        left ==> gives_some(w, keys[k].0, Scope { row: t.row, ..s }),
        !left ==> gives_some(w, keys[k].1, Scope { row: u.row, ..s }),
{
    let one_key = keys[k];
    let taken = inputs_of(chain, i);
    let (a, z) = (Scope { row: t.row, ..s }, Scope { row: u.row, ..s });
    if by_placeholder(l, chain[i].0, taken, one_key) {
        let n = choose|n: int|
            0 <= n < l.placeholders.entries().len() && shares(
                (#[trigger] l.placeholders.entries()[n]).1,
                chain[i].0,
                taken,
            ) && is_column(l, l.placeholders.entries()[n].0@, one_key);
        let name = l.placeholders.entries()[n].0@;
        assert(worth(w, one_key.0, a, held_in(w, a, name)));
        assert(worth(w, one_key.1, z, held_in(w, z, name)));
    } else if of_pair(events, chain[i].0, taken, one_key) {
        let m = choose|m: int|
            0 <= m < events.pairs@.len() && ties(#[trigger] events.pairs@[m], chain[i].0, taken)
                && is_turned(events.pairs@[m], chain[i].0, taken, one_key);
        let pair = events.pairs@[m];
        let at = lemma_places(chain, pair, i);
        if left {
            let rows = lemma_stood(l, chain, vars, own, x, i, t, p);
            let o = if at.1 == i {
                at.0
            } else {
                at.1
            };
            assert(own(o, rows[o], p[vars[o]]) && shows(input_at(l, chain, o), t.row, rows[o].row));
            assert(worth(w, one_key.0, a, (x.side)(m, at.1 == i, p[vars[o]])));
        } else {
            assert(shows(input_at(l, chain, i), u.row, u.row));
            assert(worth(w, one_key.1, z, (x.side)(m, at.1 != i, b)));
        }
    } else {
        let n = choose|n: int|
            0 <= n < taken.len() && may_time(l, (#[trigger] taken[n]) as int) && (forall|m: int|
                0 <= m < n ==> !events_at(l, #[trigger] taken[m] as int)) && reads(
                one_key.0,
                super::fits::read_term(l, taken[n] as int, "$ws"@, Ctx::Above),
            ) && reads(one_key.1, super::fits::read_term(l, chain[i].0 as int, "$ws"@, Ctx::Above));
        lemma_field_gives(w, one_key.0, carried_name(l, taken[n] as int, "$ws"@), a);
        lemma_field_gives(w, one_key.1, carried_name(l, chain[i].0 as int, "$ws"@), z);
    }
}

/// Each key of a join has a value on its side, and each test is true or not.
pub(super) proof fn lemma_link_tells(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    link: Link,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        link_on(l, events, window, chain, i, link),
        link_read(link),
    ensures
        link_tells(
            w,
            link.keys,
            link.tests,
            s,
            joint(vars, own, i),
            |u: Tuple, b: Bound| own(i, u, b),
        ),
{
    let is_left = joint(vars, own, i);
    let is_right = |u: Tuple, b: Bound| own(i, u, b);
    assert forall|t: Tuple, p: Picks, k: int|
        #![trigger is_left(t, p), link.keys[k]]
        is_left(t, p) && 0 <= k < link.keys.len() implies gives_some(
        w,
        link.keys[k].0,
        Scope { row: t.row, ..s },
    ) by {
        let b = arbitrary::<Bound>();
        lemma_picks_stand(l, events, window, chain, vars, w, s, own, x, i, t, p);
        lemma_keys_give(
            l,
            events,
            window,
            chain,
            vars,
            w,
            s,
            own,
            x,
            i,
            t,
            p,
            t,
            b,
            link.keys,
            k,
            true,
        );
    }
    assert forall|u: Tuple, b: Bound, k: int|
        #![trigger is_right(u, b), link.keys[k]]
        is_right(u, b) && 0 <= k < link.keys.len() implies gives_some(
        w,
        link.keys[k].1,
        Scope { row: u.row, ..s },
    ) by {
        let p = arbitrary::<Picks>();
        lemma_keys_give(
            l,
            events,
            window,
            chain,
            vars,
            w,
            s,
            own,
            x,
            i,
            u,
            p,
            u,
            b,
            link.keys,
            k,
            false,
        );
    }
    assert forall|t: Tuple, p: Picks, u: Tuple, b: Bound, k: int|
        #![trigger is_left(t, p), is_right(u, b), link.tests[k]]
        is_left(t, p) && is_right(u, b) && 0 <= k < link.tests.len() implies decided(
        w,
        link.tests[k],
        between(s, t.row, u.row),
    ) by {
        lemma_picks_stand(l, events, window, chain, vars, w, s, own, x, i, t, p);
        lemma_tests_where(l, events, window, chain, vars, w, s, own, x, i, t, p, u, b, link.tests);
    }
}

/// The keys and tests of a join are told of other rows on its left than those of picks, where each
/// of them stands as one of picks does ([`stands_left`]) and the join was given no condition.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_left_told(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    i: int,
    link: Link,
    is_left: spec_fn(Tuple, Picks) -> bool,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        0 < i < chain.len(),
        chain[i].1@.len() == 0,
        link_on(l, events, window, chain, i, link),
        link_read(link),
        link.var == vars[i],
        forall|t: Tuple, p: Picks| #[trigger]
            is_left(t, p) ==> stands_left(l, chain, vars, own, x, i, t, p),
    ensures
        link_tells(w, link.keys, link.tests, s, is_left, |u: Tuple, b: Bound| own(i, u, b)),
        forall|start: Value| #[trigger]
            starts_told(l, window, chain, own, start) ==> link_told(
                w,
                link.keys,
                link.tests,
                s,
                is_left,
                |u: Tuple, b: Bound| own(i, u, b),
                link.var,
                |p: Picks| may_join(l, events, window, chain, vars, w, x)(i, p),
            ),
{
    let is_right = |u: Tuple, b: Bound| own(i, u, b);
    let meets = may_join(l, events, window, chain, vars, w, x);
    assert forall|t: Tuple, p: Picks, k: int|
        #![trigger is_left(t, p), link.keys[k]]
        is_left(t, p) && 0 <= k < link.keys.len() implies gives_some(
        w,
        link.keys[k].0,
        Scope { row: t.row, ..s },
    ) by {
        let b = arbitrary::<Bound>();
        lemma_keys_give(
            l,
            events,
            window,
            chain,
            vars,
            w,
            s,
            own,
            x,
            i,
            t,
            p,
            t,
            b,
            link.keys,
            k,
            true,
        );
    }
    assert forall|u: Tuple, b: Bound, k: int|
        #![trigger is_right(u, b), link.keys[k]]
        is_right(u, b) && 0 <= k < link.keys.len() implies gives_some(
        w,
        link.keys[k].1,
        Scope { row: u.row, ..s },
    ) by {
        let p = arbitrary::<Picks>();
        lemma_keys_give(
            l,
            events,
            window,
            chain,
            vars,
            w,
            s,
            own,
            x,
            i,
            u,
            p,
            u,
            b,
            link.keys,
            k,
            false,
        );
    }
    assert forall|t: Tuple, p: Picks, u: Tuple, b: Bound, k: int|
        #![trigger is_left(t, p), is_right(u, b), link.tests[k]]
        is_left(t, p) && is_right(u, b) && 0 <= k < link.tests.len() implies decided(
        w,
        link.tests[k],
        between(s, t.row, u.row),
    ) by {
        lemma_tests_where(l, events, window, chain, vars, w, s, own, x, i, t, p, u, b, link.tests);
    }
    assert forall|start: Value| #[trigger]
        starts_told(l, window, chain, own, start) implies link_told(
        w,
        link.keys,
        link.tests,
        s,
        is_left,
        is_right,
        link.var,
        |p: Picks| meets(i, p),
    ) by {
        assert forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
            is_left(t, p) && #[trigger] is_right(u, b) implies pass(
            w,
            link.keys,
            link.tests,
            s,
            t.row,
            u.row,
        ) == meets(i, p.insert(link.var, b)) by {
            lemma_keys_where(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                start,
                link.keys,
            );
            lemma_tests_where(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                link.tests,
            );
        }
    }
}

/// The keys and tests of each join are told: they let an event stand beside those before it
/// where [`may_join`] says so.
pub(super) proof fn lemma_links_told(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    start: Value,
    links: Seq<Link>,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        starts_told(l, window, chain, own, start),
        vars == vars_of(links),
        joined_as(l, events, window, chain, links),
        forall|i: int| 0 < i < links.len() ==> link_read(#[trigger] links[i]),
    ensures
        super::paired::links_told(w, links, s, own, may_join(l, events, window, chain, vars, w, x)),
{
    let meets = may_join(l, events, window, chain, vars, w, x);
    assert forall|i: int| 0 < i < links.len() implies link_told(
        w,
        (#[trigger] links[i]).keys,
        links[i].tests,
        s,
        joint(vars_of(links), own, i),
        |u: Tuple, b: Bound| own(i, u, b),
        links[i].var,
        |p: Picks| meets(i, p),
    ) by {
        let link = links[i];
        assert(link_on(l, events, window, chain, i, link));
        assert(vars[i] == link.var);
        let is_left = joint(vars, own, i);
        let is_right = |u: Tuple, b: Bound| own(i, u, b);
        assert(link_read(link));
        lemma_link_tells(l, events, window, chain, vars, w, s, own, x, i, link);
        assert forall|t: Tuple, p: Picks, u: Tuple, b: Bound| #[trigger]
            is_left(t, p) && #[trigger] is_right(u, b) implies pass(
            w,
            link.keys,
            link.tests,
            s,
            t.row,
            u.row,
        ) == meets(i, p.insert(link.var, b)) by {
            lemma_picks_stand(l, events, window, chain, vars, w, s, own, x, i, t, p);
            lemma_keys_where(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                start,
                link.keys,
            );
            lemma_tests_where(
                l,
                events,
                window,
                chain,
                vars,
                w,
                s,
                own,
                x,
                i,
                t,
                p,
                u,
                b,
                link.tests,
            );
        }
    }
}

// ---- All of them
/// Some events pass every join where they may all stand together.
pub(super) proof fn lemma_passes_agreed(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    chain: Chained,
    vars: Seq<Text>,
    w: World,
    s: Scope,
    own: spec_fn(int, Tuple, Bound) -> bool,
    x: Said,
    p: Picks,
)
    requires
        all_told(l, events, window, chain, vars, w, s, own, x),
        p.dom() == vars.to_set(),
    ensures
        passes_upto(vars, may_join(l, events, window, chain, vars, w, x), chain.len() as int)(p)
            == agreed(l, events, window, chain, vars, w, x, p),
{
    let len = chain.len() as int;
    let meets = may_join(l, events, window, chain, vars, w, x);
    assert forall|i: int, k: int| 0 <= k <= i < len implies #[trigger] narrowed(
        p,
        vars,
        i + 1,
    )[#[trigger] vars[k]] == p[vars[k]] by {
        assert(vars.take(i + 1)[k] == vars[k]);
        assert(vars.take(i + 1).to_set().contains(vars[k]));
        assert(vars.contains(vars[k]));
        assert(p.dom().contains(vars[k]));
    }
    if passes_upto(vars, meets, len)(p) {
        assert forall|i: int| 0 < i < len implies #[trigger] keys_agree(
            l,
            events,
            chain,
            vars,
            x,
            i,
            narrowed(p, vars, i + 1),
        ) && tests_hold(l, window, chain, vars, w, x, i, narrowed(p, vars, i + 1)) by {
            assert(meets(i, narrowed(p, vars, i + 1)));
        }
        assert forall|n: int, a: int|
            0 <= n < l.placeholders.entries().len() && 0 <= a < len && #[trigger] given_to(
                l,
                chain,
                n,
                a,
            ) implies exists|k: int| #[trigger]
            is_first(l, chain, n, k) && agree(
                (x.held)(n, k, p[vars[k]]),
                (x.held)(n, a, p[vars[a]]),
            ) by {
            let k = lemma_first(l, chain, n, a);
            if k < a {
                let q = narrowed(p, vars, a + 1);
                assert(keys_agree(l, events, chain, vars, x, a, q));
                assert(q[vars[k]] == p[vars[k]] && q[vars[a]] == p[vars[a]]);
            }
            assert(is_first(l, chain, n, k));
        }
        assert forall|n: int, a: int, b: int|
            0 <= n < l.placeholders.entries().len() && 0 <= a < len && 0 <= b < len
                && #[trigger] given_to(l, chain, n, a) && #[trigger] given_to(
                l,
                chain,
                n,
                b,
            ) implies agree((x.held)(n, a, p[vars[a]]), (x.held)(n, b, p[vars[b]])) by {
            let k = choose|k: int| #[trigger]
                is_first(l, chain, n, k) && agree(
                    (x.held)(n, k, p[vars[k]]),
                    (x.held)(n, a, p[vars[a]]),
                );
            let m = choose|m: int| #[trigger]
                is_first(l, chain, n, m) && agree(
                    (x.held)(n, m, p[vars[m]]),
                    (x.held)(n, b, p[vars[b]]),
                );
            if k < m {
                assert(!given_to(l, chain, n, k));
            }
            if m < k {
                assert(!given_to(l, chain, n, m));
            }
        }
        assert forall|m: int, a: int, b: int|
            0 <= m < events.pairs@.len() && #[trigger] at_places(
                events.pairs@[m],
                chain,
                a,
                b,
            ) implies agree((x.side)(m, true, p[vars[a]]), (x.side)(m, false, p[vars[b]])) by {
            let i = if a < b {
                b
            } else {
                a
            };
            let q = narrowed(p, vars, i + 1);
            assert(keys_agree(l, events, chain, vars, x, i, q));
            assert(q[vars[a]] == p[vars[a]] && q[vars[b]] == p[vars[b]]);
        }
        assert forall|i: int, g: int| 0 < i < len && 0 <= g < chain[i].1@.len() implies #[trigger] (
        x.wheres)(i, g, narrowed(p, vars, i + 1)) by {
            assert(keys_agree(l, events, chain, vars, x, i, narrowed(p, vars, i + 1)));
        }
        assert forall|k: int, i: int|
            0 <= k < len && 0 <= i < len && k != i implies #[trigger] in_window(
            l,
            window,
            chain,
            vars,
            w,
            x,
            k,
            i,
            p,
        ) by {
            if window is Some && pivot_of(window->0.kind) == Some(chain[k].0) {
                assert(k == 0) by {
                    assert(chain[0].0 == chain[k].0);
                }
                let q = narrowed(p, vars, i + 1);
                assert(keys_agree(l, events, chain, vars, x, i, q));
                assert(in_window(l, window, chain, vars, w, x, 0, i, q));
                assert(q[vars[0]] == p[vars[0]] && q[vars[i]] == p[vars[i]]);
            }
        }
    }
    if agreed(l, events, window, chain, vars, w, x, p) {
        assert forall|i: int| 0 <= i < len implies #[trigger] meets(
            i,
            narrowed(p, vars, i + 1),
        ) by {
            let q = narrowed(p, vars, i + 1);
            if i > 0 {
                assert forall|n: int, k: int|
                    0 <= n < l.placeholders.entries().len() && k < i && #[trigger] is_first(
                        l,
                        chain,
                        n,
                        k,
                    ) && given_to(l, chain, n, i) implies agree(
                    (x.held)(n, k, q[vars[k]]),
                    (x.held)(n, i, q[vars[i]]),
                ) by {
                    assert(given_to(l, chain, n, k));
                    assert(q[vars[k]] == p[vars[k]] && q[vars[i]] == p[vars[i]]);
                }
                assert forall|m: int, a: int, b: int|
                    0 <= m < events.pairs@.len() && #[trigger] at_places(
                        events.pairs@[m],
                        chain,
                        a,
                        b,
                    ) && (a < i && b == i || a == i && b < i) implies agree(
                    (x.side)(m, true, q[vars[a]]),
                    (x.side)(m, false, q[vars[b]]),
                ) by {
                    assert(q[vars[a]] == p[vars[a]] && q[vars[b]] == p[vars[b]]);
                }
                assert forall|k: int| 0 <= k < i implies #[trigger] in_window(
                    l,
                    window,
                    chain,
                    vars,
                    w,
                    x,
                    k,
                    i,
                    q,
                ) by {
                    assert(in_window(l, window, chain, vars, w, x, k, i, p));
                    assert(q[vars[k]] == p[vars[k]] && q[vars[i]] == p[vars[i]]);
                }
            }
        }
    }
}

// ---- The rows of the joins
/// What the placeholders hold on the rows of the inputs, by what the lines about each give.
pub(super) open spec fn held_of(l: Lowering, feds: Seq<Fed>) -> spec_fn(int, int, Bound) -> Value {
    |n: int, i: int, b: Bound|
        value_at(pairs_with(feds[i].reads.bound, (feds[i].reads.values)(b)), mark(l, n))
}

/// Whether an input has the columns of the placeholders that the lines give it, and no other,
/// each with some value on each row.
pub(super) open spec fn placed(l: Lowering, chain: Chained, i: int, f: Fed) -> bool {
    &&& f.reads.input == input_at(l, chain, i)
    &&& f.names.len() == f.reads.bound.len()
    &&& forall|k: int|
        0 <= k < f.names.len() ==> (#[trigger] f.names[k])@ == f.reads.bound[k].0@
            && of_placeholder(f.names[k]@)
    &&& forall|n: int|
        0 <= n < l.placeholders.entries().len() ==> given_to(l, chain, n, i) == exists|k: int|
            0 <= k < f.names.len() && (#[trigger] f.names[k])@ == #[trigger] mark(l, n)
    &&& forall|n: int, low: Tuple, b: Bound|
        #![trigger mark(l, n), row_is(f.reads, low, b)]
        0 <= n < l.placeholders.entries().len() && given_to(l, chain, n, i) && row_is(
            f.reads,
            low,
            b,
        ) ==> !(one(
            value_at(pairs_with(f.reads.bound, (f.reads.values)(b)), mark(l, n)),
        ) is Missing)
}

/// The columns of the placeholders in a row that a join takes of one below it: those that its
/// lines give, whatever else (`mid`) is set on it.
pub(super) proof fn lemma_row_held(
    l: Lowering,
    chain: Chained,
    i: int,
    f: Fed,
    low: Tuple,
    mid: Record,
    row: Record,
    b: Bound,
    n: int,
)
    requires
        placed(l, chain, i, f),
        row_is(f.reads, low, b),
        value_at(mid, mark(l, n)) == value_at(low.row, mark(l, n)),
        carried_row(f.reads.input, f.names, mid, row),
        only_carried(f.reads.input, f.names, row),
        0 <= n < l.placeholders.entries().len(),
        f.reads.input.shown@.len() > 0 ==> f.reads.input.shown@[0] != '$',
    ensures
        if given_to(l, chain, n, i) {
            value_at(row, mark(l, n)) == one(
                value_at(pairs_with(f.reads.bound, (f.reads.values)(b)), mark(l, n)),
            ) && !(value_at(row, mark(l, n)) is Missing)
        } else {
            value_at(row, mark(l, n)) is Missing
        },
{
    let name = mark(l, n);
    if given_to(l, chain, n, i) {
        let k = choose|k: int| 0 <= k < f.names.len() && (#[trigger] f.names[k])@ == mark(l, n);
        assert(has_as(row, f.names[k]@, mid, f.names[k]@));
        let bare = choose|bare: Tuple| #[trigger]
            super::read_rows::bare_row(f.reads, bare, b) && low == (Tuple {
                row: over(bare.row, pairs_with(f.reads.bound, (f.reads.values)(b))),
                ..bare
            });
        let more = pairs_with(f.reads.bound, (f.reads.values)(b));
        lemma_over(bare.row, more, name);
        assert(!(value_at(more, name) is Missing));
        assert(value_at(mid, name) == value_at(more, name));
        lemma_column_at(mid, name);
    } else if holds(row, name) {
        assert("$ph."@ =~= name.subrange(0, "$ph."@.len() as int));
        assert(of_placeholder(name));
        if exists|of: Text| name == #[trigger] above(f.reads.input, of) {
            let of = choose|of: Text| name == #[trigger] above(f.reads.input, of);
            lemma_not_above(f.reads.input, of, name);
        } else {
            let k = choose|k: int| 0 <= k < f.names.len() && name == (#[trigger] f.names[k])@;
            assert(f.names[k]@ == mark(l, n));
        }
    }
}

/// The columns of the placeholders on the rows that the inputs give the joins.
pub(super) proof fn lemma_held_told(l: Lowering, chain: Chained, feds: Seq<Fed>, x: Said)
    requires
        feds.len() == chain.len(),
        forall|i: int| 0 <= i < feds.len() ==> placed(l, chain, i, #[trigger] feds[i]),
        x.held == held_of(l, feds),
        named_apart(inputs_at(l, chain)),
    ensures
        rows_apart(inputs_at(l, chain), own_of_feds(feds)),
        held_told(l, chain, own_of_feds(feds), x),
{
    let own = own_of_feds(feds);
    let reads = feds.map_values(|f: Fed| f.reads);
    let names = feds.map_values(|f: Fed| f.names);
    assert(reads.map_values(|r: Reads| r.input) =~= inputs_at(l, chain)) by {
        assert forall|i: int| 0 <= i < feds.len() implies reads[i].input == #[trigger] input_at(
            l,
            chain,
            i,
        ) by {
            assert(placed(l, chain, i, feds[i]));
        }
    }
    assert forall|i: int, k: int|
        0 <= i < names.len() && 0 <= k < names[i].len() implies of_placeholder(
        (#[trigger] names[i][k])@,
    ) by {
        assert(placed(l, chain, i, feds[i]));
        assert(feds[i].names[k] == names[i][k]);
    }
    lemma_own_apart(reads, names);
    assert forall|n: int, i: int, u: Tuple, b: Bound|
        #![trigger own(i, u, b), mark(l, n)]
        0 <= n < l.placeholders.entries().len() && 0 <= i < chain.len() && own(
            i,
            u,
            b,
        ) implies if given_to(l, chain, n, i) {
        value_at(u.row, mark(l, n)) == one((x.held)(n, i, b)) && !(one(
            (x.held)(n, i, b),
        ) is Missing)
    } else {
        value_at(u.row, mark(l, n)) is Missing
    } by {
        let f = feds[i];
        let name = mark(l, n);
        assert(placed(l, chain, i, f));
        assert(reads[i] == f.reads && names[i] == f.names);
        let low = choose|low: Tuple| #[trigger]
            row_is(reads[i], low, b) && u.behind == low.behind && carried_row(
                reads[i].input,
                names[i],
                low.row,
                u.row,
            ) && only_carried(reads[i].input, names[i], u.row);
        assert(inputs_at(l, chain)[i] == f.reads.input);
        lemma_row_held(l, chain, i, f, low, low.row, u.row, b, n);
    }
}

/// The plan that a join takes of an input is that of its rows with what the lines about it
/// alone give: the columns of its placeholders and its filters.
pub(super) proof fn lemma_plan_feeds(
    l: Lowering,
    events: Events,
    window: Option<Window>,
    input: int,
    j: formal::Json,
    like: Fed,
) -> (f: Fed)
    requires
        plan_of(l, events, window, input, j),
        plain_inputs(l),
        0 <= input < l.inputs@.len(),
        window matches Some(of) ==> !in_blocks(of) && !detections_at(l, input),
    ensures
        feeds(f, j),
        f.reads == (Reads { input: l.inputs@[input], bound: f.reads.bound, ..like.reads }),
        f.hold == like.hold,
        same_columns(f.reads.bound, columns_of(events.bound@[input]@)),
        same_tests(f.tests, events.filters@[input]@),
        names_of_bound(f.names, events.bound@[input]@),
        has_own(l.inputs@[input].source) ==> f.mark is None,
{
    let one = l.inputs@[input];
    let (mid, base, tag, names) = choose|
        mid: formal::Json,
        base: formal::Json,
        tag: Option<(String, Term)>,
        names: Seq<String>,
    |
        #![trigger carries(one, j, mid, tag, names), input_over(l, events, window, input, mid, base)]
        carries(one, j, mid, tag, names) && input_over(l, events, window, input, mid, base)
            && names_of_bound(names, events.bound@[input]@) && (has_own(one.source)
            ==> tag is None);
    let below = choose|below: formal::Json| #[trigger]
        reads_as_told(l, events, input, below, base) && match window {
            Some(w) => in_windows(l, input, w, mid, below),
            None => mid == below,
        };
    assert(events_at(l, input) || l.inputs@[input].source is Table);
    assert(mid == below);
    let (c, t) = choose|c: Seq<(String, Term)>, t: Seq<Predicate>| #[trigger]
        reads_over(one, below, base, c, t) && same_columns(c, columns_of(events.bound@[input]@))
            && same_tests(t, events.filters@[input]@);
    let f = Fed {
        reads: Reads { input: one, bound: c, ..like.reads },
        tests: t,
        mark: tag,
        names,
        base,
        ..like
    };
    assert(carries(f.reads.input, j, mid, f.mark, f.names) && reads_over(
        f.reads.input,
        mid,
        f.base,
        f.reads.bound,
        f.tests,
    ));
    f
}

/// The rows of the joins that `joins` writes are the members of the meaning, where `match` has no
/// window: `by_window` is of blocks and hops, `by_pivot` of `before` and `after`. Nothing is asked of the plans of the joins but that they are those
/// that `Lowering::joined` gives, nor of their keys and tests: what is asked is of each input
/// alone ([`super::fed::fed_right`], [`placed`]), of the terms of the lines about several
/// ([`all_told`]), and that the lines that were sorted hold together where the query's do.
pub(super) proof fn lemma_linked_rows(
    l: Lowering,
    events: Events,
    chain: Chained,
    w: World,
    s: Scope,
    x: Said,
    ctx: MeansCtx,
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
        vars_of(links).to_set() == variables(ctx.query).to_set(),
        feds.len() == links.len(),
        forall|i: int|
            0 <= i < links.len() ==> feeds(#[trigger] feds[i], links[i].plan) && fed_right(
                ctx,
                keep,
                links[i].var,
                feds[i],
            ) && feds[i].reads.world == w && feds[i].reads.at == s,
        joined_as(l, events, None, chain, links),
        spine(j, links, links.len() as int),
        says_plan(j, p),
        within(at, s),
        all_told(l, events, None, chain, vars_of(links), w, s, own_of_feds(feds), x),
        forall|q: Picks| #[trigger]
            all_picks(vars_of(links), options_of(ctx, keep)).contains(q) ==> (each_holds(
                vars_of(links),
                held_by(vars_of(links), feds),
            )(q) && agreed(l, events, None, chain, vars_of(links), w, x, q)) == stands(
                ctx,
                member_of(ctx, q),
            ),
    ensures
        table(w, p, at) matches Ok(rows) ==> matched(
            rows,
            joined(ctx, keep),
            row_of_member(ctx, vars_of(links), own_of_feds(feds)),
        ),
{
    let vars = vars_of(links);
    let own = own_of_feds(feds);
    let meets = may_join(l, events, None, chain, vars, w, x);
    lemma_links_read(j, p, links, links.len() as int);
    lemma_links_told(l, events, None, chain, vars, w, s, own, x, Value::Missing, links);
    let of = options_of(ctx, keep);
    assert forall|q: Picks| #[trigger] all_picks(vars, of).contains(q) implies (each_holds(
        vars,
        held_by(vars, feds),
    )(q) && passes_upto(vars, meets, links.len() as int)(q)) == stands(ctx, member_of(ctx, q)) by {
        let k = choose|k: int| 0 <= k < all_picks(vars, of).len() && all_picks(vars, of)[k] == q;
        lemma_picks_named(vars, of, k);
        lemma_passes_agreed(l, events, None, chain, vars, w, s, own, x, q);
    }
    lemma_fed_rows(ctx, keep, w, links, feds, j, p, at, s, meets);
}

} // verus!
