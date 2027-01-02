//! What a table of the lowering says of a table of the meaning.
//!
//! A [`Table`] has a plan, whose rows come as the engine has them, the order that they run in,
//! and what is known of the columns. A [`Flow`] of the meaning has its rows in their order, and
//! the same of its columns. [`flows`] is the relation between the two, and the only one: a stage
//! is proved by taking it of the table before and giving it of the table after.
//!
//! `flows(me, table, may)` says that the plan of `table` gives a table wherever it stands,
//! whatever the environment answers, while the module has the plans that `me` has names for; that
//! each of its rows is one that a condition or a value may be asked of ([`is_row`]); and that
//! `may` holds of what these rows are to the meaning:
//! - where the table has an order ([`Running::By`]), of the rows in *every* order that its keys
//!   allow, so whatever a later stage takes for the first rows is one of them;
//! - where it has none ([`Running::Unknown`]), of the rows in *some* order: no later stage may
//!   read one.
//!
//! `may` is what the meaning allows of the stages so far (`stages::run` of the first `n`), of
//! which there is more than one where rows tie.
//!
//! To use it: [`lemma_asked`] gives what each expression needs of a row, `expression::asked`.
//! To make it: [`lemma_filtered_flow`] for a stage that leaves out rows, [`lemma_mapped_flow`]
//! for one that changes each row by itself, [`lemma_wider_flow`] to say less of the tables,
//! [`lemma_placed_flow`] and [`lemma_named_flow`] for a plan with its place in the query and one
//! that is a reference, and [`lemma_eased`] for what `Session::eased` leaves. A stage that orders or cuts the rows opens
//! [`flows`] with `told::rows::lemma_keep_sorted_on`, whose orders these are.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Event, Fate, Scope, Stop, Table as Tuples, Tuple, is_order};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::event_row;
use opentide_semantics::value::{Record, Text, Value, column, one};
use opentide_semantics::words::{Dir, Place};
use vstd::prelude::*;

use super::Lowering;
use super::cells::{cell, is_plain_row, lemma_reads_itself};
use super::expression::{answers_no_span, asked, cut_free, fields_as_splunk};
use super::held::{Whole, asked_of, is_flat, laid_out};
use super::meaning::stages::{Flow, Searched, of_events, on_row};
use super::meaning::values::typing::answers_as_splunk;
use super::meaning::{Layout, On, is_arrival, open_name};
use super::table::{Running, Table};
use super::words::{lemma_spelled_within, spelled, well_spelled, within as cuts_within};
use crate::form::{Predicate, Term, Value as Formal};
use crate::made::{dressed, lemma_dressed_plan, says, says_plan};
use crate::session::{is_named, refers};
use crate::told::arranged::{arranged, lemma_kept_in_order, lemma_order_of_kept};
use crate::told::plans::{
    Ground, Names, ground, has_most, has_plans, lemma_more_names, lemma_named_table,
    lemma_table_less, lemma_table_of, table_of,
};
use crate::told::rows::{is_sorted, lemma_filter_on, lemma_map_on, set_on, within};
use crate::told::{gives, kept, true_when, worth};

verus! {

// ---- A run
/// Whether a run is one of Splunk's: its environment answers as Splunk does, and its events
/// and its lookup files hold what Splunk's do, which is what the first stage reads. Where it opens
/// the user's zone, that is a text, and what it estimates of a number is a number.
pub(in crate::spl) open spec fn as_splunk(g: Ground) -> bool {
    &&& answers_as_splunk(g.env)
    &&& answers_no_span(g.env)
    &&& (g.env.opened)(open_name("zone"@)).value is Str
    &&& forall|i: int, of: Whole|
        0 <= i < g.run.events.len() ==> #[trigger] is_row(
            g,
            of,
            of_events(),
            event_row(g.run.events[i]),
        )
    &&& super::filed::files_hold_texts(g.env)
    &&& super::counted_shares::estimates_numbers(g.env)
}

/// The plans that a lowering has names for, for the runs of which something is said: Splunk's, of
/// a module that declares the tokenizers that the lowering asked for, where the lowering reads
/// SPL's profile.
pub(in crate::spl) closed spec fn names(me: Lowering) -> Names {
    let spl = me.speaks_spl();
    Names {
        plans: me.session.named(),
        // No proof of SPL's rests on a plan being evaluated once.
        once: Seq::empty(),
        given: |g: Ground|
            spl && as_splunk(g) && spelled(me.session.cuts(), g.own) && (me.whole().runs)(g),
    }
}

/// And its run is one of those that the proof is of.
pub(in crate::spl) proof fn lemma_given_runs(me: Lowering, w: World)
    requires
        has_plans(w, names(me)),
    ensures
        (me.whole().runs)(ground(w)),
{
}

/// A module that is asked of a lowering declares its tokenizers.
pub(in crate::spl) proof fn lemma_declared(me: Lowering, w: World)
    requires
        has_plans(w, names(me)),
    ensures
        admits(w.module, w.env),
        spelled(me.session.cuts(), ground(w).own),
        as_splunk(ground(w)),
        (me.whole().runs)(ground(w)),
        me.speaks_spl(),
{
    assert((names(me).given)(ground(w)));
}

/// A module that has the plans of a lowering, spells its tokenizers, and is asked of a run of
/// Splunk's of which something is said.
pub(in crate::spl) proof fn lemma_has_plans(me: Lowering, w: World)
    requires
        admits(w.module, w.env),
        me.speaks_spl(),
        as_splunk(ground(w)),
        spelled(me.session.cuts(), ground(w).own),
        (me.whole().runs)(ground(w)),
        w.left >= me.session.named().len(),
        forall|i: int|
            0 <= i < me.session.named().len() ==> {
                let one = #[trigger] me.session.named()[i];
                w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
            },
    ensures
        has_plans(w, names(me)),
{
}

/// More tokenizers and more plans take no less for granted.
pub(in crate::spl) proof fn lemma_grown_names(me: Lowering, of: Lowering)
    requires
        me.spoken() == of.spoken(),
        me.whole() == of.whole(),
        cuts_within(of.session.cuts(), me.session.cuts()),
        me.session.named().len() >= of.session.named().len(),
        forall|i: int|
            0 <= i < of.session.named().len() ==> #[trigger] of.session.named()[i]
                == me.session.named()[i],
    ensures
        has_most(names(me), names(of)),
{
    assert forall|g: Ground| #[trigger] (names(me).given)(g) implies (names(of).given)(g) by {
        lemma_spelled_within(of.session.cuts(), me.session.cuts(), g.own);
    }
}

/// The search that a run is asked of ([`searched`](super::meaning::stages::searched)).
pub(in crate::spl) open spec fn asks_of(g: Ground, of: Whole) -> Searched {
    Searched {
        env: g.env,
        own: g.own,
        now: g.run.now,
        zone: of.zone,
        read: of.read,
        run: g.run.times(),
        events: g.run.events.map_values(|e: Event| event_row(e)),
    }
}

/// It is that of a world.
pub(in crate::spl) proof fn lemma_asks_of(w: World, of: Whole)
    ensures
        asks_of(ground(w), of) == super::meaning::stages::searched(w, of),
{
}

/// Whether each plan has a name of its own, and none that of the last.
pub(in crate::spl) open spec fn apart(named: Seq<(Text, formal::Json)>) -> bool {
    &&& !is_named(named, "main"@)
    &&& forall|i: int, j: int|
        0 <= i < j < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[j]).0
}

/// A plan with a name that no other has leaves them so.
proof fn lemma_apart_named(was: Seq<(Text, formal::Json)>, name: Text, plan: formal::Json)
    requires
        apart(was),
        !is_named(was, name),
        name != "main"@,
    ensures
        apart(was.push((name, plan))),
{
    let now = was.push((name, plan));
    assert forall|i: int| 0 <= i < was.len() implies #[trigger] now[i] == was[i] by {}
    if is_named(now, "main"@) {
        let i = choose|i: int| 0 <= i < now.len() && (#[trigger] now[i]).0 == "main"@;
        assert(was[i].0 == "main"@);
    }
}

// ---- A lowering that goes on
/// Whether a lowering goes on from another: it is asked the same, and has what that has: the
/// plans with a name, and the parts that it has cut or guessed. More may have come to them.
pub(in crate::spl) closed spec fn goes_on(me: Lowering, of: Lowering) -> bool {
    &&& me.whole() == of.whole()
    &&& me.elements() == of.elements()
    &&& me.negated == of.negated
    &&& me.spoken() == of.spoken()
    &&& has_most(names(me), names(of))
    &&& apart(of.session.named()) ==> apart(me.session.named())
    &&& well_spelled(of.session.cuts()) ==> well_spelled(me.session.cuts())
    &&& me.cut_parts().len() >= of.cut_parts().len()
    &&& forall|i: int|
        0 <= i < of.cut_parts().len() ==> me.cut_parts()[i] == #[trigger] of.cut_parts()[i]
    &&& me.guesses().len() >= of.guesses().len()
    &&& forall|i: int| 0 <= i < of.guesses().len() ==> me.guesses()[i] == #[trigger] of.guesses()[i]
}

/// The plans with a name stay where they are.
pub(in crate::spl) proof fn lemma_more_named(me: Lowering, of: Lowering)
    requires
        goes_on(me, of),
    ensures
        me.session.named().len() >= of.session.named().len(),
        forall|i: int|
            0 <= i < of.session.named().len() ==> #[trigger] of.session.named()[i]
                == me.session.named()[i],
{
    assert(names(of).plans == of.session.named() && names(me).plans == me.session.named());
}

/// The same of a condition's part, which may turn the flags, and cuts and guesses nothing.
pub(in crate::spl) closed spec fn grown(me: Lowering, of: Lowering) -> bool {
    &&& me.whole() == of.whole()
    &&& me.elements() == of.elements()
    &&& me.spoken() == of.spoken()
    &&& me.cut_parts() == of.cut_parts()
    &&& me.guesses() == of.guesses()
    &&& me.session.named() == of.session.named()
    &&& cuts_within(of.session.cuts(), me.session.cuts())
}

/// A part that changes nothing but the flags and what sets the window has grown nothing.
pub(in crate::spl) proof fn lemma_grown_flags(me: Lowering, of: Lowering)
    requires
        me.session == of.session,
        me.stays(Lowering { loose: me.loose, negated: me.negated, ..of }),
    ensures
        grown(me, of),
{
}

/// What grows twice grows.
pub(in crate::spl) proof fn lemma_grown_on(me: Lowering, mid: Lowering, of: Lowering)
    requires
        grown(me, mid),
        grown(mid, of),
    ensures
        grown(me, of),
{
}

/// The tokenizers that a word asks for grow what it is read with, and nothing else.
pub(in crate::spl) proof fn lemma_grown_cuts(me: Lowering, of: Lowering)
    requires
        me.same_but_cuts(of),
        cuts_within(of.session.cuts(), me.session.cuts()),
    ensures
        grown(me, of),
{
    reveal(Lowering::same_but_cuts);
}

/// Where the flags are as they were, a lowering that has grown goes on.
pub(in crate::spl) proof fn lemma_grown_goes_on(me: Lowering, of: Lowering)
    requires
        grown(me, of),
        me.negated == of.negated,
    ensures
        goes_on(me, of),
        cut_free(me, of),
{
    lemma_grown_names(me, of);
}

/// A lowering that has noted something of the whole module goes on.
pub(in crate::spl) proof fn lemma_noted_goes_on(me: Lowering, of: Lowering)
    requires
        me.stays(of),
    ensures
        goes_on(me, of),
        cut_free(me, of),
{
}

/// A lowering goes on from itself.
pub(in crate::spl) proof fn lemma_goes_on_itself(me: Lowering)
    ensures
        goes_on(me, me),
{
}

/// Nor does it matter whether a field may now be a list of no value.
pub(in crate::spl) proof fn lemma_emptied_goes_on(me: Lowering, of: Lowering)
    requires
        me == (Lowering { emptied: me.emptied, ..of }),
    ensures
        goes_on(me, of),
        cut_free(me, of),
        me.whole() == of.whole(),
{
}

/// What goes on is asked of the same search.
pub(in crate::spl) proof fn lemma_goes_on_same(me: Lowering, of: Lowering)
    requires
        goes_on(me, of),
    ensures
        me.whole() == of.whole(),
        me.elements() == of.elements(),
        me.negated == of.negated,
        me.spoken() == of.spoken(),
        apart(of.session.named()) ==> apart(me.session.named()),
        well_spelled(of.session.cuts()) ==> well_spelled(me.session.cuts()),
{
}

/// A module that is asked of a lowering that goes on is asked of the one before.
pub(in crate::spl) proof fn lemma_asked_before(me: Lowering, of: Lowering, w: World)
    requires
        goes_on(me, of),
        has_plans(w, names(me)),
    ensures
        has_plans(w, names(of)),
{
    let (more, less) = (names(me), names(of));
    assert((more.given)(ground(w)));
    assert forall|i: int| 0 <= i < less.plans.len() implies {
        let one = #[trigger] less.plans[i];
        w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
    } by {
        assert(less.plans[i] == more.plans[i]);
    }
}

/// What an expression leaves of a lowering goes on.
pub(in crate::spl) proof fn lemma_aside_goes_on(me: Lowering, of: Lowering)
    requires
        me.stays_but_aside(of),
    ensures
        goes_on(me, of),
{
    me.lemma_aside_cuts(of);
    lemma_grown_names(me, of);
}

/// What goes on from what goes on goes on, and where nothing was cut or guessed in all, nothing
/// was in either.
pub(in crate::spl) proof fn lemma_goes_on_after(me: Lowering, mid: Lowering, of: Lowering)
    requires
        goes_on(me, mid),
        goes_on(mid, of),
    ensures
        goes_on(me, of),
        cut_free(me, of) ==> cut_free(me, mid) && cut_free(mid, of),
        cut_free(me, mid) && cut_free(mid, of) ==> cut_free(me, of),
{
    let (a, b, c) = (names(of), names(mid), names(me));
    assert forall|i: int| 0 <= i < a.plans.len() implies #[trigger] a.plans[i] == c.plans[i] by {
        assert(a.plans[i] == b.plans[i]);
        assert(b.plans[i] == c.plans[i]);
    }
    assert forall|i: int| 0 <= i < of.cut_parts().len() implies me.cut_parts()[i]
        == #[trigger] of.cut_parts()[i] by {
        assert(mid.cut_parts()[i] == of.cut_parts()[i]);
    }
    assert forall|i: int| 0 <= i < of.guesses().len() implies me.guesses()[i]
        == #[trigger] of.guesses()[i] by {
        assert(mid.guesses()[i] == of.guesses()[i]);
    }
    if cut_free(me, of) {
        assert(mid.cut_parts() =~= of.cut_parts());
        assert(me.cut_parts() =~= mid.cut_parts());
        assert(mid.guesses() =~= of.guesses());
        assert(me.guesses() =~= mid.guesses());
    }
}

/// What a lowering that goes on says of a table: what the one before did.
pub(in crate::spl) proof fn lemma_flows_on(
    me: Lowering,
    of: Lowering,
    table: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(of, table, may),
        goes_on(me, of),
    ensures
        flows(me, table, may),
{
    lemma_placed_flow(of, table, me, table, may);
}

// ---- A row
/// Whether a row is one that an expression may be asked of, in a table whose columns are `cols`:
/// it has what they say, texts, numbers and lists of them, and one time of each kind.
pub(in crate::spl) open spec fn is_row(g: Ground, of: Whole, cols: Layout, row: Record) -> bool {
    let on = on_row(asks_of(g, of), cols, row);
    is_plain_row(row) && laid_out(on) && fields_as_splunk(on) && has_one_time(cols, row)
}

/// While `_time` and `_indextime` are the event's own, which the module has as `$time` and
/// `$arrived`, no column has their names.
pub(in crate::spl) open spec fn has_one_time(cols: Layout, row: Record) -> bool {
    &&& cols.clock is Own ==> cell(row, "_time"@) is Missing
    &&& is_arrival(cols, "_indextime"@) ==> cell(row, "_indextime"@) is Missing
}

/// Whether each row of a table is one.
pub(in crate::spl) open spec fn rows_in(g: Ground, of: Whole, f: Flow) -> bool {
    forall|i: int| 0 <= i < f.rows.len() ==> is_row(g, of, f.cols, #[trigger] f.rows[i])
}

/// The columns of a table, where no list function looks into a row.
pub(in crate::spl) open spec fn cols_of(table: Table) -> Layout {
    table.layout(Map::empty())
}

/// What an expression needs of the place it is asked at.
pub(in crate::spl) proof fn lemma_asked(me: Lowering, table: Table, w: World, at: Scope)
    requires
        has_plans(w, names(me)),
        is_row(ground(w), me.whole(), cols_of(table), at.row),
        me.elements() == Map::<Text, Text>::empty(),
    ensures
        asked(me, table, on_row(asks_of(ground(w), me.whole()), cols_of(table), at.row), w, at),
{
    let on = on_row(asks_of(ground(w), me.whole()), cols_of(table), at.row);
    assert((names(me).given)(ground(w)));
    assert(me.fits(table, on, w, at));
    assert(me.timely(on, w));
}

/// What the engine of such a run estimates of a number is a number.
pub(in crate::spl) proof fn lemma_estimates(me: Lowering, w: World)
    requires
        has_plans(w, names(me)),
    ensures
        super::counted_shares::estimates_numbers(w.env),
{
    hide(is_row);
    hide(answers_as_splunk);
    assert((names(me).given)(ground(w)));
}

// ---- An order
/// Whether a JSON names a field anywhere in it, as `{"field": name}`.
pub(in crate::spl) open spec fn names_field(j: formal::Json, name: Text) -> bool
    decreases j,
{
    match j {
        formal::Json::List(items) => exists|i: int|
            0 <= i < items.len() && names_field(#[trigger] items[i], name),
        formal::Json::Object(members) => exists|i: int|
            0 <= i < members.len() && {
                let one = #[trigger] members[i];
                (one.0 == "field"@ && one.1 == formal::Json::Str(name)) || names_field(one.1, name)
            },
        _ => false,
    }
}

/// Whether the terms of an order have these values on each row: one value each, that does not
/// change with the columns it does not name.
pub(in crate::spl) open spec fn keys_known(
    of: Names,
    keys: Seq<(Term, bool)>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    &&& forall|g: Ground, row: Record| #[trigger] values(g, row).len() == keys.len()
    &&& forall|w: World, here: Scope, k: int|
        has_plans(w, of) && is_plain_row(here.row) && 0 <= k < keys.len() ==> #[trigger] worth(
            w,
            keys[k].0,
            here,
            values(ground(w), here.row)[k],
        )
    &&& forall|g: Ground, row: Record, k: int|
        is_plain_row(row) && 0 <= k < keys.len() ==> is_flat(#[trigger] values(g, row)[k]) && one(
            values(g, row)[k],
        ) == values(g, row)[k]
    &&& forall|g: Ground, a: Record, b: Record, k: int|
        #![trigger values(g, a)[k], values(g, b)[k]]
        is_plain_row(a) && is_plain_row(b) && 0 <= k < keys.len() && (forall|name: Text|
            names_field(keys[k].0.formal(), name) ==> #[trigger] column(Value::Map(a), name)
                == column(Value::Map(b), name)) ==> values(g, a)[k] == values(g, b)[k]
}

/// The directions of an order: what lacks a key comes last.
pub(in crate::spl) open spec fn ways(keys: Seq<(Term, bool)>) -> Seq<(Dir, Place)> {
    keys.map_values(
        |k: (Term, bool)|
            (
                if k.1 {
                    Dir::Desc
                } else {
                    Dir::Asc
                },
                Place::Last,
            ),
    )
}

/// The values of a table's keys, none where it has no order.
pub(in crate::spl) open spec fn order_known(
    of: Names,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    match order {
        Running::By(keys) => keys_known(of, keys@, values),
        Running::Unknown => true,
    }
}

/// Whether the rows may be read in this order.
pub(in crate::spl) open spec fn may_run(
    g: Ground,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    rows: Tuples,
    found: Seq<int>,
) -> bool {
    &&& is_order(found, rows.len())
    &&& order matches Running::By(keys) ==> is_sorted(
        rows,
        found,
        ways(keys@),
        |row: Record| values(g, row),
    )
}

/// The rows of a plan, in an order, as the meaning has them.
pub(in crate::spl) open spec fn flow_in(cols: Layout, rows: Tuples, found: Seq<int>) -> Flow {
    Flow { rows: arranged(rows, found), cols }
}

// ---- The relation
/// Whether these are the rows of a table of which `may` holds, as the head of this module says.
pub(in crate::spl) open spec fn flowing(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
) -> bool {
    &&& forall|i: int| 0 <= i < rows.len() ==> is_row(g, of, cols, (#[trigger] rows[i]).row)
    &&& if order is By {
        forall|found: Seq<int>| #[trigger]
            may_run(g, order, values, rows, found) ==> may(g, flow_in(cols, rows, found))
    } else {
        exists|found: Seq<int>| #[trigger]
            may_run(g, order, values, rows, found) && may(g, flow_in(cols, rows, found))
    }
}

/// [`flowing`], as `told::plans` asks for it.
pub(in crate::spl) open spec fn as_told(
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Tuples) -> bool {
    |g: Ground, rows: Tuples| flowing(g, of, cols, order, values, may, rows)
}

/// What a table of the lowering says of the tables of the meaning: `may` holds of what its plan
/// gives. The head of this module says how.
#[verifier::opaque]
pub(in crate::spl) open spec fn flows(
    me: Lowering,
    table: Table,
    may: spec_fn(Ground, Flow) -> bool,
) -> bool {
    &&& me.elements() == Map::<Text, Text>::empty()
    &&& exists|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), table.order, values) && table_of(
            table.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(table), table.order, values, may),
        )
}

/// Whether some table that is allowed, with these columns, has a row.
pub(in crate::spl) open spec fn is_among(
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    cols: Layout,
    row: Record,
) -> bool {
    exists|f: Flow| #[trigger] may(g, f) && f.cols == cols && f.rows.contains(row)
}

/// Each row of a plan is in a table that is allowed.
pub(in crate::spl) proof fn lemma_among(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
    i: int,
)
    requires
        flowing(g, of, cols, order, values, may, rows),
        0 <= i < rows.len(),
    ensures
        is_among(may, g, cols, rows[i].row),
{
    let found = lemma_a_flow(g, of, cols, order, values, may, rows);
    crate::told::arranged::lemma_order_has(found, rows.len(), i);
    let k = choose|k: int| 0 <= k < found.len() && found[k] == i;
    let f = flow_in(cols, rows, found);
    assert(f.rows[k] == rows[i].row);
    assert(may(g, f) && f.rows.contains(rows[i].row));
}

/// There is one, whatever the order.
pub(in crate::spl) proof fn lemma_a_flow(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
) -> (found: Seq<int>)
    requires
        flowing(g, of, cols, order, values, may, rows),
    ensures
        may_run(g, order, values, rows, found),
        may(g, flow_in(cols, rows, found)),
{
    if let Running::By(keys) = order {
        let found = crate::told::arranged::lemma_some_order(
            rows,
            ways(keys@),
            |row: Record| values(g, row),
        );
        assert(may_run(g, order, values, rows, found));
        found
    } else {
        choose|found: Seq<int>| #[trigger]
            may_run(g, order, values, rows, found) && may(g, flow_in(cols, rows, found))
    }
}

/// What is allowed is allowed where more is.
pub(in crate::spl) proof fn lemma_wider_flow(
    me: Lowering,
    table: Table,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, table, may),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(table) && rows_in(g, me.whole(), f) ==> more(g, f),
    ensures
        flows(me, table, more),
{
    reveal(flows);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), table.order, values) && table_of(
            table.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(table), table.order, values, may),
        );
    let (of, cols) = (me.whole(), cols_of(table));
    let (a, b) = (
        as_told(of, cols, table.order, values, may),
        as_told(of, cols, table.order, values, more),
    );
    assert forall|g: Ground, rows: Tuples| #[trigger] a(g, rows) implies b(g, rows) by {
        assert(flowing(g, of, cols, table.order, values, may, rows));
        assert forall|found: Seq<int>|
            may_run(g, table.order, values, rows, found) && may(
                g,
                flow_in(cols, rows, found),
            ) implies #[trigger] more(g, flow_in(cols, rows, found)) by {
            assert(rows_in(g, of, flow_in(cols, rows, found)));
        }
    }
    lemma_table_less(table.plan.formal(), names(me), a, b);
}

/// Another lowering that has the names of this one, and may have more, says the same of a table
/// with the same columns whose plan is the same but for its place in the query.
pub(in crate::spl) proof fn lemma_placed_flow(
    me: Lowering,
    from: Table,
    after: Lowering,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        after.whole() == me.whole(),
        after.elements() == me.elements(),
        has_most(names(after), names(me)),
        dressed(to.plan.formal(), from.plan.formal()) || to.plan == from.plan,
        cols_of(to) == cols_of(from),
        to.order == from.order,
    ensures
        flows(after, to, may),
{
    reveal(flows);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(from), from.order, values, may),
        );
    let told = as_told(me.whole(), cols_of(from), from.order, values, may);
    lemma_more_names(from.plan.formal(), names(me), names(after), told);
    lemma_dressed_table(to.plan.formal(), from.plan.formal(), names(after), told);
    lemma_more_known(names(me), names(after), from.order, values);
}

/// The place of a plan says nothing of what it gives.
proof fn lemma_dressed_table(
    r: formal::Json,
    j: formal::Json,
    of: Names,
    told: spec_fn(Ground, Tuples) -> bool,
)
    requires
        table_of(j, of, told),
        dressed(r, j) || r == j,
    ensures
        table_of(r, of, told),
{
    if r != j {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, of) && #[trigger] says_plan(r, p) implies (#[trigger] gives_table(
            w,
            p,
            at,
        ) matches Ok(rows) && told(ground(w), rows)) by {
            lemma_dressed_plan(r, j, p);
        }
    }
}

/// Names for more plans change no key.
proof fn lemma_more_known(
    of: Names,
    more: Names,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        order_known(of, order, values),
        has_most(more, of),
    ensures
        order_known(more, order, values),
{
    assert forall|w: World| #[trigger] has_plans(w, more) implies has_plans(w, of) by {
        assert forall|i: int| 0 <= i < of.plans.len() implies {
            let one = #[trigger] of.plans[i];
            w.module.plans.contains_key(one.0) && says_plan(one.1, w.module.plans[one.0])
        } by {
            assert(of.plans[i] == more.plans[i]);
        }
    }
}

/// A reference to a plan that has just been given a name says what the plan does.
pub(in crate::spl) proof fn lemma_named_flow(
    me: Lowering,
    from: Table,
    after: Lowering,
    to: Table,
    name: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        after.whole() == me.whole(),
        after.elements() == me.elements(),
        after.spoken() == me.spoken(),
        names(after).plans == names(me).plans.push((name, from.plan.formal())),
        has_most(names(after), names(me)),
        refers(to.plan.formal(), name),
        cols_of(to) == cols_of(from),
        to.order == from.order,
    ensures
        flows(after, to, may),
{
    reveal(flows);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(from), from.order, values, may),
        );
    let told = as_told(me.whole(), cols_of(from), from.order, values, may);
    lemma_named_table(from.plan.formal(), to.plan.formal(), name, names(me), names(after), told);
    lemma_more_known(names(me), names(after), from.order, values);
}

/// The same, of a plan that `Session::plan` has named.
pub(in crate::spl) proof fn lemma_planned_flow(
    me: Lowering,
    from: Table,
    after: Lowering,
    to: Table,
    name: Text,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        after.whole() == me.whole(),
        after.elements() == me.elements(),
        after.spoken() == me.spoken(),
        after.session.named() == me.session.named().push((name, from.plan.formal())),
        after.session.cuts() == me.session.cuts(),
        refers(to.plan.formal(), name),
        cols_of(to) == cols_of(from),
        to.order == from.order,
    ensures
        flows(after, to, may),
        has_most(names(after), names(me)),
{
    lemma_grown_names(after, me);
    lemma_named_flow(me, from, after, to, name, may);
}

/// A table whose plan has got a name (`Session::eased`) is the table, and the lowering goes on.
pub(in crate::spl) proof fn lemma_eased(was: Lowering, from: Table, me: Lowering, to: Table)
    requires
        me == (Lowering { session: me.session, ..was }),
        to == (Table { plan: to.plan, ..from }),
        to.plan == from.plan && me.session.named() == was.session.named() || exists|name: Text|
            !is_named(was.session.named(), name) && name != "main"@ && me.session.named()
                == was.session.named().push((name, from.plan.formal())) && #[trigger] refers(
                to.plan.formal(),
                name,
            ),
        me.session.speaks() == was.session.speaks(),
        me.session.alone() == was.session.alone(),
        me.session.large() == was.session.large(),
        me.session.cuts() == was.session.cuts(),
    ensures
        goes_on(me, was),
        cut_free(me, was),
        forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(was, from, may) ==> flows(me, to, may),
{
    lemma_grown_names(me, was);
    assert(apart(was.session.named()) ==> apart(me.session.named())) by {
        if apart(was.session.named()) && me.session.named() != was.session.named() {
            let name = choose|name: Text|
                !is_named(was.session.named(), name) && name != "main"@ && me.session.named()
                    == was.session.named().push((name, from.plan.formal())) && #[trigger] refers(
                    to.plan.formal(),
                    name,
                );
            lemma_apart_named(was.session.named(), name, from.plan.formal());
        }
    }
    assert(goes_on(me, was)) by {}
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
        flows(was, from, may) implies flows(me, to, may) by {
        if to.plan == from.plan && me.session.named() == was.session.named() {
            lemma_placed_flow(was, from, me, to, may);
        } else {
            let name = choose|name: Text|
                !is_named(was.session.named(), name) && name != "main"@ && me.session.named()
                    == was.session.named().push((name, from.plan.formal())) && #[trigger] refers(
                    to.plan.formal(),
                    name,
                );
            lemma_named_flow(was, from, me, to, name, may);
        }
    }
}

// ---- A stage that leaves out rows
/// A filter whose condition is true of the rows for which `holds` is.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_filtered_flow(
    me: Lowering,
    from: Table,
    to: Table,
    test: Predicate,
    holds: spec_fn(Ground, Record) -> bool,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        cols_of(to) == cols_of(from),
        to.order == from.order,
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(from.plan.formal(), *input) && says(test.formal(), condition)),
        forall|w: World, here: Scope|
            has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(from), here.row)
                && is_among(may, ground(w), cols_of(from), here.row) ==> #[trigger] true_when(
                w,
                test,
                here,
                holds(ground(w), here.row),
            ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) ==> more(
                g,
                Flow { rows: f.rows.filter(|row: Record| holds(g, row)), cols: f.cols },
            ),
    ensures
        flows(me, to, more),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, cols, from.order, values, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            let keep = |row: Record| holds(g, row);
            let good = |row: Record| is_row(g, of, cols, row) && is_among(may, g, cols, row);
            let input = *p->Filter_input;
            lemma_table_of(w, from.plan.formal(), input, at.part(0), all, told);
            let rows = gives_table(w, input, at.part(0))->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                lemma_among(g, of, cols, from.order, values, may, rows, i);
            }
            assert forall|here: Scope|
                within(here, at) && good(here.row) implies #[trigger] crate::told::tells(
                w,
                p->Filter_condition,
                here,
                keep(here.row),
            ) by {
                assert(true_when(w, test, here, holds(g, here.row)));
            }
            lemma_filter_on(w, p, at, keep, good);
            lemma_kept_flows(g, of, cols, from.order, values, may, more, keep, rows);
        }
    }
}

/// The rows that are kept.
proof fn lemma_kept_flows(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
    keep: spec_fn(Record) -> bool,
    rows: Tuples,
)
    requires
        flowing(g, of, cols, order, values, may, rows),
        forall|f: Flow| #[trigger]
            may(g, f) && f.cols == cols ==> more(
                g,
                Flow { rows: f.rows.filter(keep), cols: f.cols },
            ),
    ensures
        flowing(g, of, cols, order, values, more, kept(rows, keep)),
{
    let some = kept(rows, keep);
    assert forall|i: int| 0 <= i < some.len() implies is_row(
        g,
        of,
        cols,
        (#[trigger] some[i]).row,
    ) by {
        let f = |one: Tuple| keep(one.row);
        rows.lemma_filter_contains_rev(f, some[i]);
        let j = choose|j: int| 0 <= j < rows.len() && rows[j] == some[i];
        assert(is_row(g, of, cols, rows[j].row));
    }
    if let Running::By(keys) = order {
        let read = |row: Record| values(g, row);
        assert forall|left: Seq<int>| #[trigger] may_run(g, order, values, some, left) implies more(
            g,
            flow_in(cols, some, left),
        ) by {
            let found = lemma_order_of_kept(rows, ways(keys@), read, keep, left);
            assert(may_run(g, order, values, rows, found));
            let f = flow_in(cols, rows, found);
            assert(may(g, f));
            assert(more(g, Flow { rows: f.rows.filter(keep), cols: f.cols }));
        }
    } else {
        let found = choose|found: Seq<int>| #[trigger]
            may_run(g, order, values, rows, found) && may(g, flow_in(cols, rows, found));
        let left = lemma_kept_in_order(rows, keep, found);
        let f = flow_in(cols, rows, found);
        assert(more(g, Flow { rows: f.rows.filter(keep), cols: f.cols }));
        assert(may_run(g, order, values, some, left));
    }
}

// ---- A stage that changes each row by itself
/// Whether a plan is a `map` of another that makes of each row what `made` says.
pub(in crate::spl) open spec fn is_mapped(
    me: Lowering,
    from: Table,
    to: Table,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
    p: means::Plan,
) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && says_plan(from.plan.formal(), *input)
        && exists|cells: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        cells_made(me, from, may, made, set, keep, drop, cells)
}

/// Whether these are the values that a `map` sets.
pub(in crate::spl) open spec fn cells_made(
    me: Lowering,
    from: Table,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
    set: Seq<(Text, means::Term)>,
    keep: Option<means::Naming>,
    drop: means::Naming,
    cells: spec_fn(Ground, Record) -> Seq<Value>,
) -> bool {
    &&& forall|w: World, here: Scope, k: int|
        has_plans(w, names(me)) && is_row(ground(w), me.whole(), cols_of(from), here.row)
            && is_among(may, ground(w), cols_of(from), here.row) && 0 <= k < set.len()
            ==> #[trigger] gives(w, set[k].1, here, cells(ground(w), here.row)[k])
    &&& forall|g: Ground, row: Record|
        is_row(g, me.whole(), cols_of(from), row) && is_among(may, g, cols_of(from), row)
            ==> #[trigger] made(g, row) == set_on(row, set, keep, drop, cells(g, row))
}

/// Whether two orders are of as many keys, each the same way.
pub(in crate::spl) open spec fn same_ways(from: Running, to: Running) -> bool {
    match (from, to) {
        (Running::By(old), Running::By(new)) => ways(new@) == ways(old@),
        (Running::Unknown, Running::Unknown) => true,
        _ => false,
    }
}

/// Whether a row is one of a table that is allowed, in a run of Splunk's.
pub(in crate::spl) open spec fn is_given(
    me: Lowering,
    table: Table,
    may: spec_fn(Ground, Flow) -> bool,
    g: Ground,
    row: Record,
) -> bool {
    &&& is_run(me, g)
    &&& is_row(g, me.whole(), cols_of(table), row)
    &&& is_among(may, g, cols_of(table), row)
}

/// Whether a run is one that has the plans with a name, and of which something is said.
pub(in crate::spl) open spec fn is_run(me: Lowering, g: Ground) -> bool {
    exists|w: World| #[trigger] has_plans(w, names(me)) && ground(w) == g
}

/// A `map`: each row as `made` makes it. `values` are the values of the keys that [`flows`] has
/// of the rows before, and `new` those of the rows after.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_mapped_by(
    me: Lowering,
    from: Table,
    to: Table,
    made: spec_fn(Ground, Record) -> Record,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    new: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        me.elements() == Map::<Text, Text>::empty(),
        table_of(
            from.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(from), from.order, values, may),
        ),
        order_known(names(me), to.order, new),
        same_ways(from.order, to.order),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_mapped(me, from, to, may, made, p),
        forall|g: Ground, row: Record|
            is_given(me, from, may, g, row) ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                #[trigger] made(g, row),
            ) && (from.order is By ==> new(g, made(g, row)) == values(g, row)),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) && is_run(me, g) && rows_in(g, me.whole(), f)
                ==> more(g, made_flow(g, made, cols_of(to), f)),
    ensures
        flows(me, to, more),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, cols_of(to), to.order, new, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            let good = |row: Record| is_row(g, of, cols, row) && is_among(may, g, cols, row);
            assert(is_mapped(me, from, to, may, made, p));
            if let means::Plan::Map { input, set, keep, drop } = p {
                let cells = choose|cells: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
                    cells_made(me, from, may, made, set, keep, drop, cells);
                let read = |row: Record| cells(g, row);
                lemma_table_of(w, from.plan.formal(), *input, at.part(0), all, told);
                let rows = gives_table(w, *input, at.part(0))->Ok_0;
                assert(flowing(g, of, cols, from.order, values, may, rows));
                assert(is_run(me, g));
                assert forall|i: int| 0 <= i < rows.len() implies good(#[trigger] rows[i].row) by {
                    lemma_among(g, of, cols, from.order, values, may, rows, i);
                }
                assert forall|here: Scope, k: int|
                    within(here, at) && good(here.row) && 0 <= k
                        < set.len() implies #[trigger] gives(
                    w,
                    set[k].1,
                    here,
                    read(here.row)[k],
                ) by {
                    assert(gives(w, set[k].1, here, cells(g, here.row)[k]));
                }
                lemma_map_on(w, p, at, read, good);
                let out = rows.map_values(|t: Tuple| Tuple { row: made(g, t.row), ..t });
                assert(gives_table(w, p, at)->Ok_0 =~= out) by {
                    assert forall|i: int| 0 <= i < rows.len() implies made(
                        g,
                        #[trigger] rows[i].row,
                    ) == set_on(rows[i].row, set, keep, drop, read(rows[i].row)) by {
                        assert(good(rows[i].row));
                    }
                }
                assert forall|i: int| 0 <= i < rows.len() implies is_given(
                    me,
                    from,
                    may,
                    g,
                    #[trigger] rows[i].row,
                ) by {
                    assert(good(rows[i].row));
                }
                lemma_made_flows(me, g, from, to, made, values, new, may, more, rows);
            }
        }
    }
}

/// A table with each row as `made` makes it.
pub(in crate::spl) open spec fn made_flow(
    g: Ground,
    made: spec_fn(Ground, Record) -> Record,
    cols: Layout,
    f: Flow,
) -> Flow {
    Flow { rows: f.rows.map_values(|row: Record| made(g, row)), cols }
}

/// The rows, each as it is made.
proof fn lemma_made_flows(
    me: Lowering,
    g: Ground,
    from: Table,
    to: Table,
    made: spec_fn(Ground, Record) -> Record,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    new: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
    rows: Tuples,
)
    requires
        flowing(g, me.whole(), cols_of(from), from.order, values, may, rows),
        same_ways(from.order, to.order),
        forall|i: int|
            0 <= i < rows.len() ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                made(g, #[trigger] rows[i].row),
            ) && (from.order is By ==> new(g, made(g, rows[i].row)) == values(g, rows[i].row)),
        forall|f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) && rows_in(g, me.whole(), f) ==> more(
                g,
                made_flow(g, made, cols_of(to), f),
            ),
    ensures
        flowing(
            g,
            me.whole(),
            cols_of(to),
            to.order,
            new,
            more,
            rows.map_values(|t: Tuple| Tuple { row: made(g, t.row), ..t }),
        ),
{
    let out = rows.map_values(|t: Tuple| Tuple { row: made(g, t.row), ..t });
    let (cols, next) = (cols_of(from), cols_of(to));
    assert forall|found: Seq<int>|
        is_order(found, rows.len()) && may(g, flow_in(cols, rows, found)) implies #[trigger] more(
        g,
        flow_in(next, out, found),
    ) by {
        let f = flow_in(cols, rows, found);
        assert(rows_in(g, me.whole(), f));
        assert(more(g, made_flow(g, made, next, f)));
        assert(made_flow(g, made, next, f).rows =~= arranged(out, found));
    }
    if from.order is By {
        let old = match from.order {
            Running::By(keys) => keys,
            Running::Unknown => arbitrary(),
        };
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, to.order, new, out, found) implies more(g, flow_in(next, out, found)) by {
            let (was, is) = (|row: Record| values(g, row), |row: Record| new(g, row));
            assert(is_sorted(rows, found, ways(old@), was)) by {
                assert forall|i: int, j: int|
                    #![trigger found[i], found[j]]
                    0 <= i < j < found.len() implies !(crate::told::rows::stands(
                    ways(old@),
                    opentide_semantics::keys::as_keys(was(rows[found[i]].row)),
                    opentide_semantics::keys::as_keys(was(rows[found[j]].row)),
                    ways(old@).len(),
                ) is After) by {
                    assert(is(out[found[i]].row) == was(rows[found[i]].row));
                    assert(is(out[found[j]].row) == was(rows[found[j]].row));
                }
            }
            assert(may_run(g, from.order, values, rows, found));
        }
    } else {
        let found = choose|found: Seq<int>| #[trigger]
            may_run(g, from.order, values, rows, found) && may(g, flow_in(cols, rows, found));
        assert(may_run(g, to.order, new, out, found));
    }
}

/// A `map` that changes no column that the keys of the order name: the order stays.
pub(in crate::spl) proof fn lemma_mapped_flow(
    me: Lowering,
    from: Table,
    to: Table,
    made: spec_fn(Ground, Record) -> Record,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        to.order == from.order,
        from.order matches Running::By(keys) ==> forall|g: Ground, row: Record, k: int, name: Text|
            is_given(me, from, may, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                name,
            ) ==> column(Value::Map(#[trigger] made(g, row)), name) == #[trigger] column(
                Value::Map(row),
                name,
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> is_mapped(me, from, to, may, made, p),
        forall|g: Ground, row: Record|
            is_given(me, from, may, g, row) ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                #[trigger] made(g, row),
            ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) && is_run(me, g) && rows_in(g, me.whole(), f)
                ==> more(g, made_flow(g, made, cols_of(to), f)),
    ensures
        flows(me, to, more),
{
    reveal(flows);
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(names(me), from.order, values) && table_of(
            from.plan.formal(),
            names(me),
            as_told(me.whole(), cols_of(from), from.order, values, may),
        );
    assert forall|g: Ground, row: Record|
        is_given(me, from, may, g, row) && from.order is By implies values(
        g,
        #[trigger] made(g, row),
    ) == values(g, row) by {
        if let Running::By(keys) = from.order {
            let after = made(g, row);
            assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] values(g, after)[k]
                == values(g, row)[k] by {
                assert(keys@[k].0.formal() == keys@[k].0.formal());
                assert forall|name: Text|
                    names_field(keys@[k].0.formal(), name) implies #[trigger] column(
                    Value::Map(after),
                    name,
                ) == column(Value::Map(row), name) by {
                    assert(column(Value::Map(row), name) == column(Value::Map(row), name));
                }
            }
            assert(values(g, after) =~= values(g, row));
        }
    }
    lemma_mapped_by(me, from, to, made, may, more, values, values);
}

// ---- A stage that makes one row of each
/// Whether a plan gives for each row of a table one row, as `made` makes it.
pub(in crate::spl) open spec fn makes_each(
    me: Lowering,
    from: Table,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
    p: means::Plan,
) -> bool {
    forall|w: World, at: Scope|
        #![trigger gives_table(w, p, at)]
        has_plans(w, names(me)) ==> each_from(me, from, may, made, w, gives_table(w, p, at))
}

/// Whether these rows are those of the table in one run, each as `made` makes it.
pub(in crate::spl) open spec fn each_from(
    me: Lowering,
    from: Table,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
    w: World,
    out: opentide_semantics::env::Fate<Tuples>,
) -> bool {
    exists|input: means::Plan, there: Scope|
        says_plan(from.plan.formal(), input) && one_of_each(
            me,
            from,
            may,
            made,
            ground(w),
            #[trigger] gives_table(w, input, there),
            out,
        )
}

/// The same of the rows, where all that are read are allowed.
pub(in crate::spl) open spec fn one_of_each(
    me: Lowering,
    from: Table,
    may: spec_fn(Ground, Flow) -> bool,
    made: spec_fn(Ground, Record) -> Record,
    g: Ground,
    rows: opentide_semantics::env::Fate<Tuples>,
    out: opentide_semantics::env::Fate<Tuples>,
) -> bool {
    match (rows, out) {
        (Ok(rows), Ok(out)) => (forall|i: int|
            0 <= i < rows.len() ==> is_given(me, from, may, g, #[trigger] rows[i].row)) ==> {
            &&& out.len() == rows.len()
            &&& forall|i: int|
                0 <= i < out.len() ==> (#[trigger] out[i]).row == made(g, rows[i].row)
        },
        (Ok(rows), Err(_)) => !forall|i: int|
            0 <= i < rows.len() ==> is_given(me, from, may, g, #[trigger] rows[i].row),
        _ => true,
    }
}

/// What is said of rows goes by the rows, and not by the events behind them.
proof fn lemma_same_flowing(
    g: Ground,
    of: Whole,
    cols: Layout,
    order: Running,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
    a: Tuples,
    b: Tuples,
)
    requires
        flowing(g, of, cols, order, values, may, a),
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> (#[trigger] a[i]).row == b[i].row,
    ensures
        flowing(g, of, cols, order, values, may, b),
{
    assert forall|i: int| 0 <= i < b.len() implies is_row(g, of, cols, (#[trigger] b[i]).row) by {
        assert(a[i].row == b[i].row);
    }
    assert forall|found: Seq<int>| #[trigger]
        may_run(g, order, values, b, found) == may_run(g, order, values, a, found) && (is_order(
            found,
            a.len(),
        ) ==> flow_in(cols, a, found) == flow_in(cols, b, found)) by {
        if is_order(found, a.len()) {
            assert forall|i: int| 0 <= i < found.len() implies a[#[trigger] found[i]].row
                == b[found[i]].row by {
                crate::told::arranged::lemma_order_has(found, a.len(), found[i]);
            }
            assert(arranged(a, found) =~= arranged(b, found));
        }
    }
    if order is By {
        assert forall|found: Seq<int>| #[trigger] may_run(g, order, values, b, found) implies may(
            g,
            flow_in(cols, b, found),
        ) by {
            assert(may_run(g, order, values, a, found));
        }
    } else {
        let found = choose|found: Seq<int>| #[trigger]
            may_run(g, order, values, a, found) && may(g, flow_in(cols, a, found));
        assert(may_run(g, order, values, b, found) == may_run(g, order, values, a, found));
        assert(may(g, flow_in(cols, b, found)));
    }
}

/// A plan that makes one row of each, and changes no column that the keys of the order name: the
/// order stays.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_each_flow(
    me: Lowering,
    from: Table,
    to: Table,
    made: spec_fn(Ground, Record) -> Record,
    may: spec_fn(Ground, Flow) -> bool,
    more: spec_fn(Ground, Flow) -> bool,
)
    requires
        flows(me, from, may),
        to.order == from.order,
        from.order matches Running::By(keys) ==> forall|g: Ground, row: Record, k: int, name: Text|
            is_given(me, from, may, g, row) && 0 <= k < keys@.len() && names_field(
                (#[trigger] keys@[k]).0.formal(),
                name,
            ) ==> column(Value::Map(#[trigger] made(g, row)), name) == #[trigger] column(
                Value::Map(row),
                name,
            ),
        forall|p: means::Plan| #[trigger]
            says_plan(to.plan.formal(), p) ==> makes_each(me, from, may, made, p),
        forall|g: Ground, row: Record|
            is_given(me, from, may, g, row) ==> is_row(
                g,
                me.whole(),
                cols_of(to),
                #[trigger] made(g, row),
            ),
        forall|g: Ground, f: Flow| #[trigger]
            may(g, f) && f.cols == cols_of(from) && is_run(me, g) && rows_in(g, me.whole(), f)
                ==> more(g, made_flow(g, made, cols_of(to), f)),
    ensures
        flows(me, to, more),
{
    reveal(flows);
    let (of, cols, all) = (me.whole(), cols_of(from), names(me));
    let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
        order_known(all, from.order, values) && table_of(
            from.plan.formal(),
            all,
            as_told(of, cols, from.order, values, may),
        );
    assert forall|g: Ground, row: Record|
        is_given(me, from, may, g, row) && from.order is By implies values(
        g,
        #[trigger] made(g, row),
    ) == values(g, row) by {
        lemma_keys_stay(me, from, values, g, row, made(g, row));
    }
    let told = as_told(of, cols, from.order, values, may);
    let next = as_told(of, cols_of(to), to.order, values, more);
    assert(table_of(to.plan.formal(), all, next)) by {
        reveal(table_of);
        assert forall|w: World, p: means::Plan, at: Scope|
            has_plans(w, all) && #[trigger] says_plan(to.plan.formal(), p) implies (
        #[trigger] gives_table(w, p, at) matches Ok(rows) && next(ground(w), rows)) by {
            let g = ground(w);
            assert(makes_each(me, from, may, made, p));
            assert(each_from(me, from, may, made, w, gives_table(w, p, at)));
            let (input, there) = choose|input: means::Plan, there: Scope|
                says_plan(from.plan.formal(), input) && one_of_each(
                    me,
                    from,
                    may,
                    made,
                    g,
                    #[trigger] gives_table(w, input, there),
                    gives_table(w, p, at),
                );
            lemma_table_of(w, from.plan.formal(), input, there, all, told);
            let rows = gives_table(w, input, there)->Ok_0;
            assert(flowing(g, of, cols, from.order, values, may, rows));
            assert(is_run(me, g));
            assert forall|i: int| 0 <= i < rows.len() implies is_given(
                me,
                from,
                may,
                g,
                #[trigger] rows[i].row,
            ) by {
                lemma_among(g, of, cols, from.order, values, may, rows, i);
            }
            lemma_made_flows(me, g, from, to, made, values, values, may, more, rows);
            let out = rows.map_values(|t: Tuple| Tuple { row: made(g, t.row), ..t });
            lemma_same_flowing(
                g,
                of,
                cols_of(to),
                to.order,
                values,
                more,
                out,
                gives_table(w, p, at)->Ok_0,
            );
        }
    }
}

/// The keys of the order are worth the same on a row that has the columns they name.
proof fn lemma_keys_stay(
    me: Lowering,
    from: Table,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    g: Ground,
    row: Record,
    after: Record,
)
    requires
        order_known(names(me), from.order, values),
        is_plain_row(row) && is_plain_row(after),
        from.order matches Running::By(keys) && forall|k: int, name: Text|
            0 <= k < keys@.len() && names_field((#[trigger] keys@[k]).0.formal(), name)
                ==> #[trigger] column(Value::Map(row), name) == column(Value::Map(after), name),
    ensures
        values(g, after) == values(g, row),
{
    if let Running::By(keys) = from.order {
        assert forall|k: int| 0 <= k < keys@.len() implies #[trigger] values(g, after)[k] == values(
            g,
            row,
        )[k] by {
            assert(keys@[k].0.formal() == keys@[k].0.formal());
            assert forall|name: Text|
                names_field(keys@[k].0.formal(), name) implies #[trigger] column(
                Value::Map(after),
                name,
            ) == column(Value::Map(row), name) by {
                assert(column(Value::Map(row), name) == column(Value::Map(row), name));
            }
        }
        assert(values(g, after) =~= values(g, row));
    }
}

} // verus!
