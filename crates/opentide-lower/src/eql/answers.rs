//! What is proved of the module of a whole query: that its plan "main" gives what the query
//! finds, and of that what its pipes keep (`answers_query`).
//!
//! Only ghost code: a normal build has none of it.
use super::meaning::pipes::{asked_by, found, unplaced};
use super::pipes::Rows;
use super::pipes::asked::{asks_by, gives_by};
use super::pipes::given::{May, Named, given, gives_so, is_read, still, then};
use super::pipes::piped::piping;
use super::read::{events_of, every, finds, lemma_alike, lemma_source};
use super::sample::claims::{finds_sample, is_claimed_sample, is_found_sample, is_left_out_sample};
use super::sequence::is_never_said;
use super::whole::{
    finds_sequence, has_plans, is_asked_whole, is_claimed, is_found, is_left_out, ties_in,
};
use super::{Context, Work};
use crate::form::{Plan, Value as _};
use crate::kuery::{meaning as kibana, reads_all};
use crate::made::{dressed, lemma_dressed_plan, lemma_there, module_says, says_plan};
use crate::session::is_named;
use crate::told::{kept, lemma_kept_all};
use opentide_eql::reading::{Asks, Events, Query, Sample, Sequence};
use opentide_semantics::algebra::seqs::lemma_filter_has;
use opentide_semantics::canonical::member;
use opentide_semantics::env::{Event, Fate, Scope, Stop, Table, Tuple};
use opentide_semantics::formed::admits;
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::{first_in, last_in};
use opentide_semantics::meaning::{World, table, time_or_missing};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{event_row, named, stored};
use opentide_semantics::value::{Record, Text, Value, holds, one, own, with};
use opentide_semantics::words::Clock;
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;

verus! {

/// The tree of a text: `None` where it does not parse, `Some(None)` where it has no query.
pub uninterp spec fn tree_of(source: Text) -> Option<Option<Query>>;

// ---- What a query finds
/// What a query may find in a run, before its pipes:
///
/// - `category where condition`: the events of the indices that meet it, in their order.
/// - `sequence`: a row for each that Elasticsearch finds, in the runs that something is
///   claimed of (`is_claimed`). Or, where nothing is known of the rows (`Rows::Unsure`), what
///   Elasticsearch says when it is asked the whole query: `is_known_as` says when that may be.
/// - `sample`: the same, with `is_claimed_sample` and `is_left_out_sample`.
/// - `join`, which Elasticsearch refuses: what it says when it is asked.
pub(super) open(super) spec fn finds_query(work: Work, of: Rows, asks: Asks) -> May {
    |w: World, out: Fate<Table>|
        {
            let events = events_of(w, work.names());
            match asks {
                Asks::Events(q) => out == Ok::<Table, Stop>(
                    kept(events, |row: Record| work.met(q)(w, row)),
                ),
                Asks::Sequence(q) => if of is Unsure {
                    asked_by(w.env, "sequence"@, seq![q.text@], events, out)
                } else {
                    is_claimed(work.log_of(w), q, ties_in(work, w)) ==> is_found(
                        out,
                        work.log_of(w),
                        q,
                    )
                },
                Asks::Sample(q) => is_left_out_sample(work, q) && asked_by(
                    w.env,
                    "sample"@,
                    seq![q.text@],
                    events,
                    out,
                ) || (is_claimed_sample(work.log_of(w), q) ==> is_found_sample(
                    out,
                    work.log_of(w),
                    q,
                )),
                Asks::Join(text) => asked_by(w.env, "join"@, seq![text@], events, out),
            }
        }
}

/// Whether the pipes know what the query finds as the meaning says it. Or they know nothing,
/// and then each of them is asked: of an event query only where it names no category, so that
/// it may be the same for every event, of a sequence only where the whole query is asked, for a
/// reason that has a name (`is_left_out`), and of every sample and `join`. A sequence that
/// `is_never_said` is always asked.
pub(super) open(super) spec fn is_known_as(work: Work, of: Rows, asks: Asks) -> bool {
    match asks {
        Asks::Events(q) => of.found() == found(asks) || of is Unsure && q.category is None,
        Asks::Sequence(q) => if of is Unsure {
            is_left_out(work, q)
        } else {
            of is Sequences && !is_never_said(work, q)
        },
        Asks::Sample(_) | Asks::Join(_) => of is Unsure,
    }
}

// ---- The module
/// Whether this is the lowering of a query with nothing done yet: what is said of it depends
/// on nothing but the query's text, the request, whether the indices are of ECS, and the
/// language that the open values are named after.
pub(super) open(super) spec fn begins(work: Work, source: Text, context: Context<'_>) -> bool {
    &&& work.context == context
    &&& work.lower.source@ == source
    &&& work.lower.renamed is None
    &&& work.lower.s.follows().says().language == "eql"@
    &&& work.lower.of_ecs() == (context.indices@.len() > 0 && kibana::hold_ecs(context.indices@))
}

/// Whether no event of a run has a field that is named as a column of the module's own: "a
/// field whose own name starts with `$` is written with two".
pub open spec fn names_fields(w: World) -> bool {
    forall|i: int, k: int|
        0 <= i < w.run.events.len() && 0 <= k < w.run.events[i].fields.len() ==> !own(
            (#[trigger] w.run.events[i].fields[k]).0,
        )
}

/// Whether the plan "main" of a module gives, wherever a run of it reads it, what the query
/// finds (`finds_query`), and of that what its pipes keep (`meaning::pipes::piped`). A run has
/// one step left for each plan of the module.
///
/// What the pipes keep of events is said where no event has a column `$place`
/// (`meaning::pipes::unplaced`), as is so in every run that `names_fields`
/// (`lemma_unplaced`).
pub closed spec fn answers_query(
    m: means::Module,
    source: Text,
    context: Context<'_>,
    query: Query,
) -> bool {
    &&& m.plans.dom().contains("main"@)
    &&& exists|work: Work, of: Rows|
        #![trigger begins(work, source, context), is_known_as(work, of, query.asks)]
        begins(work, source, context) && is_known_as(work, of, query.asks) && forall|
            w: World,
            at: Scope,
        |
            w.module == m && admits(w.module, w.env) && w.left >= m.plans.dom().len() && at.of
                == Map::<Text, Record>::empty() ==> #[trigger] gives_so(
                w,
                m.plans["main"@],
                at,
                then(finds_query(work, of, query.asks), piping(context, of, query.pipes@)),
            )
}

/// A row of the events is one of the run's.
proof fn lemma_is_event(w: World, names: Seq<Text>, i: int) -> (e: int)
    requires
        0 <= i < events_of(w, names).len(),
    ensures
        0 <= e < w.run.events.len(),
        events_of(w, names)[i].row == event_row(w.run.events[e]),
{
    let edges = w.run.edges;
    let from = time_or_missing(w.run.start);
    let to = time_or_missing(w.run.end);
    let read = |v: Event|
        {
            let at = if Clock::Time is Time {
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
    let seen = w.run.events.filter(read);
    assert(events_of(w, names) == seen.map_values(
        |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
    ));
    assert(seen.contains(seen[i]));
    lemma_filter_has(w.run.events, read, seen[i]);
    choose|e: int| 0 <= e < w.run.events.len() && w.run.events[e] == seen[i]
}

/// A record has a name exactly when one of its columns does.
proof fn lemma_holds(r: Record, name: Text)
    ensures
        holds(r, name) <==> exists|k: int| 0 <= k < r.len() && (#[trigger] r[k]).0 == name,
    decreases r.len(),
{
    if r.len() > 0 {
        let rest = r.drop_last();
        lemma_holds(rest, name);
        if r.last().0 == name {
            assert(r[r.len() - 1].0 == name);
        } else if holds(r, name) {
            let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).0 == name;
            assert(r[k].0 == name);
        } else {
            assert forall|k: int| 0 <= k < r.len() implies (#[trigger] r[k]).0 != name by {
                if k < rest.len() {
                    assert(rest[k].0 != name);
                }
            }
        }
    }
}

/// Of the events of a query, the pipes' own condition on the rows before them holds.
pub(super) proof fn lemma_unplaced(w: World, names: Seq<Text>)
    requires
        names_fields(w),
    ensures
        unplaced(events_of(w, names)),
{
    let rows = events_of(w, names);
    let place = "$place"@;
    reveal_strlit("$place");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    assert(place[0] == '$' && place[1] == 'p');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    assert forall|i: int, k: int| 0 <= i < rows.len() && 0 <= k < rows[i].row.len() implies (
    #[trigger] rows[i].row[k]).0 != place by {
        if rows[i].row[k].0 == place {
            let e = lemma_is_event(w, names, i);
            let v = w.run.events[e];
            let fields = stored(v.fields);
            let one = with(fields, "$time"@, Value::Time(v.time));
            let two = with(one, "$arrived"@, Value::Time(v.arrived));
            let three = with(two, "$id"@, Value::Str(v.id));
            lemma_holds(event_row(v), place);
            lemma_holds(fields, place);
            assert(holds(event_row(v), place));
            lemma_with(three, "$source"@, Value::Str(v.source), place);
            lemma_with(two, "$id"@, Value::Str(v.id), place);
            lemma_with(one, "$arrived"@, Value::Time(v.arrived), place);
            lemma_with(fields, "$time"@, Value::Time(v.time), place);
            let n = choose|n: int| 0 <= n < fields.len() && (#[trigger] fields[n]).0 == place;
            let kept = |c: (Text, Value)| !(c.1 is Missing);
            assert(fields.contains(fields[n]));
            lemma_filter_has(v.fields, kept, fields[n]);
            let f = choose|f: int| 0 <= f < v.fields.len() && v.fields[f] == fields[n];
            assert(!own(w.run.events[e].fields[f].0));
        }
    }
}

// ---- What each kind of query gives
/// A box over every event asks about them.
pub(super) proof fn lemma_asked_whole(
    r: Plan,
    j: formal::Json,
    input: Plan,
    names: Seq<Text>,
    name: Text,
    text: Text,
)
    requires
        dressed(r.formal(), j),
        asks_by(input.formal(), j, name, seq![text]),
        forall|p: means::Plan| #[trigger] says_plan(input.formal(), p) ==> reads_all(p, names),
    ensures
        is_asked_whole(r, names, name, text),
{
    lemma_source(input, names);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r.formal(), p) && admits(w.module, w.env) implies asked_by(
        w.env,
        name,
        seq![text],
        events_of(w, names),
        #[trigger] table(w, p, at),
    ) by {
        lemma_dressed_plan(r.formal(), j, p);
        let q = p->Opaque_inputs[0];
        assert(gives_by(w, q, p, at, name, seq![text]));
        assert(finds(q, names, every()));
        assert(table(w, q, at.part(0)) == Ok::<Table, Stop>(
            kept(events_of(w, names), |row: Record| every()(w, row)),
        ));
        lemma_kept_all(events_of(w, names), |row: Record| every()(w, row));
    }
}

/// The events that meet a query.
pub(super) proof fn lemma_given_events(work: Work, of: Events, rows: Rows, plan: Plan, named: Named)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(plan.formal(), p) ==> finds(p, work.names(), work.met(of)),
    ensures
        given(plan.formal(), named, finds_query(work, rows, Asks::Events(of))),
{
    let may = finds_query(work, rows, Asks::Events(of));
    let met = work.met(of);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(plan.formal(), p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        may,
    ) by {
        assert(finds(p, work.names(), met));
        let events = events_of(w, work.names());
        assert(table(w, p, at) == Ok::<Table, Stop>(kept(events, |row: Record| met(w, row))));
        assert(events == events_of(still(w), work.names()));
        assert forall|row: Record| #[trigger] met(w, row) == met(still(w), row) by {}
        lemma_alike(events, |row: Record| met(w, row), |row: Record| met(still(w), row));
    }
}

/// The sequences.
pub(super) proof fn lemma_given_sequence(
    work: Work,
    q: Sequence,
    of: Rows,
    plan: Plan,
    named: Named,
)
    requires
        of is Unsure ==> is_asked_whole(plan, work.names(), "sequence"@, q.text@),
        !(of is Unsure) ==> finds_sequence(work, named, plan, q),
    ensures
        given(plan.formal(), named, finds_query(work, of, Asks::Sequence(q))),
{
    let may = finds_query(work, of, Asks::Sequence(q));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(plan.formal(), p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        may,
    ) by {
        let out = table(w, p, at);
        assert(events_of(w, work.names()) == events_of(still(w), work.names()));
        assert(work.log_of(w) == work.log_of(still(w)));
        assert(ties_in(work, w) == ties_in(work, still(w)));
        assert(has_plans(w, named));
    }
}

/// The samples.
pub(super) proof fn lemma_given_sample(work: Work, q: Sample, plan: Plan, named: Named)
    requires
        is_left_out_sample(work, q) && is_asked_whole(plan, work.names(), "sample"@, q.text@)
            || finds_sample(work, plan, q),
    ensures
        given(plan.formal(), named, finds_query(work, Rows::Unsure, Asks::Sample(q))),
{
    let may = finds_query(work, Rows::Unsure, Asks::Sample(q));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(plan.formal(), p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        may,
    ) by {
        let out = table(w, p, at);
        assert(events_of(w, work.names()) == events_of(still(w), work.names()));
        assert(work.log_of(w) == work.log_of(still(w)));
    }
}

/// What Elasticsearch says of a `join`.
pub(super) proof fn lemma_given_join(work: Work, text: String, plan: Plan, named: Named)
    requires
        is_asked_whole(plan, work.names(), "join"@, text@),
    ensures
        given(plan.formal(), named, finds_query(work, Rows::Unsure, Asks::Join(text))),
{
    let may = finds_query(work, Rows::Unsure, Asks::Join(text));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(plan.formal(), p) && is_read(w, at, named) implies #[trigger] gives_so(
        w,
        p,
        at,
        may,
    ) by {
        let out = table(w, p, at);
        assert(events_of(w, work.names()) == events_of(still(w), work.names()));
    }
}

// ---- From the drafts to the module
/// Whether the plans that have a name have one each, and none is "main".
pub(super) open(super) spec fn are_parts_apart(named: Named) -> bool {
    &&& forall|i: int, k: int|
        0 <= i < k < named.len() ==> (#[trigger] named[i]).0 != (#[trigger] named[k]).0
    &&& !is_named(named, "main"@)
}

/// A module of the parts and "main" has each under its name, and no fewer plans than parts
/// and one.
proof fn lemma_has_parts(m: means::Module, named: Named, main: formal::Json)
    requires
        are_parts_apart(named),
        module_says(m, named.push(("main"@, main))),
    ensures
        m.plans.dom().contains("main"@),
        says_plan(main, m.plans["main"@]),
        forall|i: int|
            0 <= i < named.len() ==> m.plans.contains_key((#[trigger] named[i]).0) && says_plan(
                named[i].1,
                m.plans[named[i].0],
            ),
        named.len() < m.plans.dom().len(),
{
    let all = named.push(("main"@, main));
    let last = named.len() as int;
    assert(all[last] == ("main"@, main));
    assert forall|i: int| 0 <= i < all.len() implies member(all, (#[trigger] all[i]).0) == Some(
        all[i].1,
    ) by {
        assert forall|n: int| i < n < all.len() implies (#[trigger] all[n]).0 != all[i].0 by {
            assert(all[i] == named[i]);
            if n < last {
                assert(all[n] == named[n]);
            }
        }
        lemma_there(all, i);
    }
    assert(m.plans.dom().contains("main"@));
    assert forall|i: int| 0 <= i < named.len() implies m.plans.contains_key((#[trigger] named[i]).0)
        && says_plan(named[i].1, m.plans[named[i].0]) by {
        assert(all[i] == named[i]);
        assert(m.plans.dom().contains(named[i].0));
    }
    let names = all.map_values(|one: (Text, formal::Json)| one.0);
    assert forall|i: int, j: int|
        0 <= i < names.len() && 0 <= j < names.len() && i != j implies names[i] != names[j] by {
        let (a, b) = if i < j {
            (i, j)
        } else {
            (j, i)
        };
        assert(all[a] == named[a]);
        if b < last {
            assert(all[b] == named[b]);
        }
    }
    names.unique_seq_to_set();
    assert forall|name: Text| #[trigger]
        names.to_set().contains(name) implies m.plans.dom().contains(name) by {
        let i = choose|i: int| 0 <= i < names.len() && names[i] == name;
        assert(all[i].0 == name);
    }
    lemma_len_subset(names.to_set(), m.plans.dom());
}

/// What the draft "main" gives, the module's does.
pub(super) proof fn lemma_answers(
    m: means::Module,
    work: Work,
    named: Named,
    main: formal::Json,
    of: Rows,
    query: Query,
)
    requires
        work.lower.renamed is None,
        work.lower.s.follows().says().language == "eql"@,
        work.lower.of_ecs() == (work.context.indices@.len() > 0 && kibana::hold_ecs(
            work.context.indices@,
        )),
        is_known_as(work, of, query.asks),
        are_parts_apart(named),
        module_says(m, named.push(("main"@, main))),
        m.once == Set::<Text>::empty(),
        given(
            main,
            named,
            then(finds_query(work, of, query.asks), piping(work.context, of, query.pipes@)),
        ),
    ensures
        answers_query(m, work.lower.source@, work.context, query),
{
    lemma_has_parts(m, named, main);
    let may = then(finds_query(work, of, query.asks), piping(work.context, of, query.pipes@));
    assert(begins(work, work.lower.source@, work.context));
    assert forall|w: World, at: Scope|
        w.module == m && admits(w.module, w.env) && w.left >= m.plans.dom().len() && at.of == Map::<
            Text,
            Record,
        >::empty() implies #[trigger] gives_so(w, m.plans["main"@], at, may) by {
        assert(is_read(w, at, named));
    }
}

} // verus!
