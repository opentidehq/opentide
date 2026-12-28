//! From the node of a sequence to the machine of the definition: what its plan is read as,
//! what its terms read of a row, and that this mirrors the query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_eql::reading::{Sequence as Matched, Term as Written};
use opentide_semantics::env::{Scope, Stop, Table, each, taken, taken_if};
use opentide_semantics::equation::{ending as ending_of, sequence_is};
use opentide_semantics::json as formal;
use opentide_semantics::keys::{By, Reads};
use opentide_semantics::meaning::{
    World, missing_key as lacking_of, often, ordering, reads as reads_of, says as says_of,
    step as step_of, steps as steps_of, table,
};
use opentide_semantics::module as means;
use opentide_semantics::sequence::{Entry, Found, Search, SequenceOf, StepOf, beside, fits, slots};
use opentide_semantics::spelled::lemma_field;
use opentide_semantics::value::{Key as Joined, Record, Text, Value};
use opentide_semantics::words::{Edge, Edges, ListKey, MissingKey, PickKind, Place, StepTies};
use vstd::prelude::*;

use super::super::Context;
use super::super::meaning::column_of;
use super::super::meaning::read_as as renamed_as;
use super::super::meaning::sequences::{span_of, times};
use super::super::meaning::steps::{Log, field_of};
use super::super::mirrors::{
    has_read, is_not_said, is_ordered_as, is_read_by, is_read_by_until, mirrors, passes_as, stages,
};
use super::passes::{lemma_passes, stand_alike};
use super::{
    Holds, Turned, around, held, is_apart_from, is_sequence_said, is_step_said, lemma_span,
    name_of_step, open_named, order_said, row_at, tie_column, time_column, time_field, where_of,
};
use crate::form::{Term, Value as _};
use crate::made::nodes::says_step;
use crate::made::{Reads as _, each as each_of, says_plan, says_term, terms_say};
use crate::told::pending::{Readings, is_waiting, read_as, reads, wanted_of};
use crate::told::{alike, gives, second, tells, worth};

verus! {

// To the semantics.
/// Whether the input a draft names has these rows, wherever it stands.
pub open spec fn has_table(w: World, input: formal::Json, rows: Table) -> bool {
    forall|x: means::Plan, at: Scope|
        says_plan(input, x) ==> #[trigger] table(w, x, at) == Ok::<Table, Stop>(rows)
}

/// Whether each term of a key has the value said of its row, wherever it stands.
pub open spec fn are_worth(w: World, by: Seq<Term>, values: Seq<spec_fn(Record) -> Value>) -> bool {
    &&& values.len() == by.len()
    &&& forall|j: int, at: Scope|
        0 <= j < by.len() ==> #[trigger] worth(w, by[j], at, (values[j])(at.row))
}

// How the definition reads the plan.
/// Whether each step of the machine is the step of the plan it is read from, over its table.
pub open spec fn steps_read(
    w: World,
    found: Seq<StepOf>,
    of: Seq<means::Step>,
    tables: Seq<Table>,
) -> bool {
    &&& found.len() == of.len()
    &&& forall|n: int|
        0 <= n < of.len() ==> #[trigger] found[n] == (StepOf {
            name: of[n].name,
            table: tables[n],
            by: reads_of(w, of[n].by),
            condition: says_of(w, of[n].condition),
            within: None,
            edge: None,
            forbid: of[n].forbid,
            ties: taken_if(w.env, of[n].ties),
        })
}

/// The steps are read, each over the table of its events.
pub(in crate::eql) proof fn lemma_steps_read(
    w: World,
    of: Seq<means::Step>,
    at: Scope,
    tables: Seq<Table>,
)
    requires
        tables.len() == of.len(),
        forall|n: int|
            0 <= n < of.len() ==> (#[trigger] of[n]).within is None && of[n].edge is None,
        forall|n: int, below: Scope|
            0 <= n < of.len() ==> #[trigger] table(w, *of[n].input, below) == Ok::<Table, Stop>(
                tables[n],
            ),
    ensures
        steps_of(w, of, at) matches Ok(found) && steps_read(w, found, of, tables),
{
    reveal(opentide_semantics::meaning::steps);
    reveal(opentide_semantics::meaning::step);
    reveal(opentide_semantics::meaning::reads);
    reveal(opentide_semantics::meaning::says);
    broadcast use {opentide_semantics::spent::each_is_there, lemma_each_stops};

    match steps_of(w, of, at) {
        Err(stop) => {
            // The closure of the definition stops for one step, which its table rules out.
            let (i, below) = choose|i: int, below: Scope|
                0 <= i < of.len() && #[trigger] table(w, *of[i].input, below) == Err::<Table, Stop>(
                    stop,
                );
            assert(table(w, *of[i].input, below) == Ok::<Table, Stop>(tables[i]));
        },
        Ok(found) => {
            assert forall|n: int| 0 <= n < of.len() implies #[trigger] found[n] == (StepOf {
                name: of[n].name,
                table: tables[n],
                by: reads_of(w, of[n].by),
                condition: says_of(w, of[n].condition),
                within: None,
                edge: None,
                forbid: of[n].forbid,
                ties: taken_if(w.env, of[n].ties),
            }) by {
                let below = at.part(n as nat);
                assert(step_of(w, of[n], below) == Ok::<StepOf, Stop>(found[n]));
                assert(table(w, *of[n].input, below) == Ok::<Table, Stop>(tables[n]));
            }
        },
    }
}

/// Where `each` stops, one of its numbers does.
broadcast proof fn lemma_each_stops<T>(n: nat, f: spec_fn(int) -> Result<T, Stop>)
    ensures
        #[trigger] each(n, f) matches Err(stop) ==> exists|i: int|
            0 <= i < n && #[trigger] f(i) == Err::<T, Stop>(stop),
    decreases n,
{
    if n > 0 {
        lemma_each_stops((n - 1) as nat, f);
        match each((n - 1) as nat, f) {
            Err(stop) => {
                let i = choose|i: int| 0 <= i < n - 1 && #[trigger] f(i) == Err::<T, Stop>(stop);
                assert(0 <= i < n && f(i) == Err::<T, Stop>(stop));
            },
            Ok(done) => {
                if let Err(stop) = f(n - 1) {
                    assert(f(n - 1) == Err::<T, Stop>(stop));
                }
            },
        }
    }
}

/// The order goes by the columns of `order_said`.
proof fn lemma_order_read(w: World, keys: Seq<means::OrderKey>, context: Context<'_>)
    requires
        keys == order_said(context, Place::Last),
    ensures
        ({
            let order = ordering(w, means::Choice::Set(keys));
            &&& order.len() == keys.len()
            &&& forall|j: int|
                0 <= j < order.len() ==> (#[trigger] order[j]).dir is Asc && order[j].missing
                    == if j == 0 {
                    Place::First
                } else {
                    Place::Last
                }
            &&& forall|at: Scope| #[trigger]
                (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context)))
            &&& tie_column(context) matches Some(tie) ==> forall|at: Scope| #[trigger]
                (order[1].term)(at) == Ok::<Value, Stop>(held(at.row, tie))
        }),
{
    reveal(opentide_semantics::meaning::ordering);
    reveal(opentide_semantics::meaning::by);
    let order = ordering(w, means::Choice::Set(keys));
    assert forall|at: Scope| #[trigger]
        (order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context))) by {
        lemma_field(w, time_column(context), None, at);
    }
    if let Some(tie) = tie_column(context) {
        assert forall|at: Scope| #[trigger]
            (order[1].term)(at) == Ok::<Value, Stop>(held(at.row, tie)) by {
            lemma_field(w, tie, None, at);
        }
    }
}

/// What the plan of the node is, as the machine's sequence over the tables of its steps:
/// its steps and its options.
proof fn lemma_plan_read(
    w: World,
    p: means::Plan,
    at: Scope,
    node: Turned,
    until_of: Option<(formal::Json, Seq<Term>)>,
    tables: Seq<Table>,
    until_table: Table,
) -> (res: (SequenceOf, Seq<means::Step>))
    requires
        is_sequence_said(p, node, until_of),
        node.within matches Some(within) ==> span_of(within) matches Some(span) && span <= i64::MAX,
        node.missing matches Some(c) ==> exists|k: MissingKey|
            (k is Same || k is Drop) && c.formal() == #[trigger] k.formal(),
        tables.len() == node.steps.len(),
        forall|n: int|
            0 <= n < node.steps.len() ==> {
                &&& (#[trigger] p->Sequence_steps[n]).within is None
                &&& p->Sequence_steps[n].edge is None
            },
        forall|n: int, below: Scope|
            0 <= n < node.steps.len() ==> #[trigger] table(w, *p->Sequence_steps[n].input, below)
                == Ok::<Table, Stop>(tables[n]),
        until_of matches Some((input, _)) ==> forall|x: means::Plan, below: Scope|
            says_plan(input, x) ==> #[trigger] table(w, x, below) == Ok::<Table, Stop>(until_table),
    ensures
        ({
            let (s, of) = res;
            &&& of == p->Sequence_steps
            &&& of.len() == node.steps.len()
            &&& table(w, p, at) == opentide_semantics::sequence::sequence(
                w.env,
                s,
                w.run.times(),
                at.part(9),
            )
            &&& steps_read(w, s.steps, of, tables)
            &&& s.times.len() == of.len()
            &&& forall|n: int|
                0 <= n < of.len() ==> #[trigger] s.times[n] == often(w.env, of[n].times)
            &&& s.order == ordering(w, means::Choice::Set(node.order))
            &&& s.in_order
            &&& !s.reuse
            &&& s.ties == if second(w.env, open_named(node.language, "ties"@)) {
                StepTies::Apart
            } else {
                StepTies::Pick
            }
            &&& s.ties is Pick || s.ties is Apart
            &&& s.within == match node.within {
                Some(within) => Some(Value::Duration(span_of(within)->0)),
                None => None,
            }
            &&& s.edge == match node.within {
                Some(_) => Some(Edge::Stays),
                None => None,
            }
            &&& !s.settled
            &&& s.pick is Pending
            &&& node.missing is None ==> s.missing is Same
            &&& node.missing is Some ==> s.missing is Same || s.missing is Drop
            &&& forall|k: MissingKey|
                node.missing matches Some(c) && c.formal() == #[trigger] k.formal() ==> s.missing
                    == k
            &&& s.list == if node.missing is Some {
                ListKey::Each
            } else {
                ListKey::Whole
            }
            &&& until_of is None ==> s.until is None
            &&& until_of matches Some((_, by)) ==> (s.until matches Some((rows, terms, edges)) && (
            p->Sequence_until matches Some(u) && rows == until_table && edges is RightOpen && terms
                == reads_of(w, u.by) && terms_say(each_of(by), u.by)))
        }),
{
    let of = p->Sequence_steps;
    assert(of.len() == node.steps.len()) by {
        assert(each_of(node.steps)->List_0.len() == node.steps.len());
    }
    lemma_steps_read(w, of, at.part(0), tables);
    let found = steps_of(w, of, at.part(0))->Ok_0;
    let until = p->Sequence_until;
    let ending = match until {
        None => None,
        Some(u) => Some((until_table, reads_of(w, u.by), taken(w.env, u.edges))),
    };
    let order = ordering(w, p->Sequence_order);
    let lacking = lacking_of(w, p->Sequence_missing);
    let s = opentide_semantics::meaning::sequence_of(w.env, p, found, order, ending, lacking);
    sequence_is(w, p, at);
    assert(ending_of(w, until, at.part(1)) == Ok::<Option<(Table, Seq<Reads>, Edges)>, Stop>(
        ending,
    )) by {
        if let Some(u) = until {
            let (input, _) = until_of->0;
            assert(table(w, *u.input, at.part(1)) == Ok::<Table, Stop>(until_table));
        }
    }
    reveal(opentide_semantics::meaning::sequence_of);
    reveal(opentide_semantics::meaning::missing_key);
    if let Some(within) = node.within {
        lemma_span(within);
    }
    if let Some(c) = node.missing {
        let word = choose|k: MissingKey|
            (k is Same || k is Drop) && c.formal() == #[trigger] k.formal();
        word.lemma_reads();
        assert forall|k: MissingKey| c.formal() == #[trigger] k.formal() implies s.missing == k by {
            k.lemma_reads();
        }
    }
    (s, of)
}

/// The scope a step's `where` is asked in beside the rows found so far. Where it stands
/// says nothing.
pub open spec fn asked_scope(s: SequenceOf, row: Entry, found: Found) -> Scope {
    let x = Search {
        seq: s,
        slots: slots(s, s.steps.len()),
        wanted: wanted_of(s),
        tables: arbitrary(),
        until: arbitrary(),
        broken: arbitrary(),
        run: arbitrary(),
        at: arbitrary(),
    };
    beside(x, Scope::empty(arbitrary()).on(row.nth, row.tuple.row), found)
}

// What the terms read of a row.
/// What the terms of the node read: the keys, the columns of the order, and whether a row
/// passes what `where_of` asks of its step.
pub open spec fn readings(
    w: World,
    s: SequenceOf,
    context: Context<'_>,
    language: Text,
    steps: Seq<Written>,
    keys: Seq<Seq<spec_fn(Record) -> Value>>,
    until_keys: Seq<spec_fn(Record) -> Value>,
) -> Readings {
    Readings {
        keys,
        until: until_keys,
        order: Seq::new(
            s.order.len(),
            |j: int|
                |row: Record|
                    held(
                        row,
                        if j == 0 {
                            time_column(context)
                        } else {
                            tie_column(context)->0
                        },
                    ),
        ),
        passes: |n: int, row: Entry, found: Found|
            match where_of(
                time_column(context),
                tie_column(context),
                open_named(language, "tiebreaker"@),
                steps,
                n,
            ) {
                Some(holds) => holds(w, asked_scope(s, row, found)),
                None => true,
            },
    }
}

/// Key terms read what they are worth.
pub(in crate::eql) proof fn lemma_read_key(
    w: World,
    by: Seq<Term>,
    terms: Seq<means::Term>,
    values: Seq<spec_fn(Record) -> Value>,
)
    requires
        terms_say(each_of(by), terms),
        are_worth(w, by, values),
    ensures
        read_as(reads_of(w, terms), values),
{
    reveal(opentide_semantics::meaning::reads);
    assert(each_of(by)->List_0.len() == by.len());
    assert forall|j: int, at: Scope| 0 <= j < reads_of(w, terms).len() implies #[trigger] (reads_of(
        w,
        terms,
    )[j])(at) == Ok::<Value, Stop>((values[j])(at.row)) by {
        assert(says_term(each_of(by)->List_0[j], terms[j]));
        assert(worth(w, by[j], at, (values[j])(at.row)));
        reveal(gives);
        assert(alike(at, at));
    }
}

/// Which rows stand beside a row does not depend on where it is asked.
proof fn lemma_beside_alike(x: Search, y: Search, a: Scope, b: Scope, found: Found)
    requires
        x.seq == y.seq,
        x.slots == y.slots,
        x.wanted == y.wanted,
        a.row == b.row,
        a.of == b.of,
    ensures
        beside(x, a, found).row == beside(y, b, found).row,
        beside(x, a, found).of == beside(y, b, found).of,
    decreases found.len(),
{
    if found.len() == 0 || found.len() > x.wanted.len() {
    } else {
        lemma_beside_alike(x, y, a, b, found.drop_last());
    }
}

/// What `where_of` asks reads the row and the rows of the other steps, nothing else.
proof fn lemma_where_alike(
    time: Text,
    tie: Option<Text>,
    open: Text,
    steps: Seq<Written>,
    n: int,
    w: World,
    a: Scope,
    b: Scope,
)
    requires
        a.row == b.row,
        a.of == b.of,
    ensures
        where_of(time, tie, open, steps, n) matches Some(holds) ==> holds(w, a) == holds(w, b),
{
    let beside_them = around(steps, n);
    assert(is_apart_from(w, a, time, beside_them) == is_apart_from(w, b, time, beside_them)) by {
        assert forall|i: int| 0 <= i < beside_them.len() implies #[trigger] row_at(
            a,
            beside_them[i]->0 as int,
        ) == row_at(b, beside_them[i]->0 as int) by {}
    }
}

/// The terms of the machine's sequence read the readings, where no other side is named.
proof fn lemma_readings(
    w: World,
    s: SequenceOf,
    of: Seq<means::Step>,
    context: Context<'_>,
    language: Text,
    steps: Seq<Written>,
    bys: Seq<Seq<Term>>,
    keys: Seq<Seq<spec_fn(Record) -> Value>>,
    until_by: Seq<Term>,
    until_terms: Seq<means::Term>,
    until_keys: Seq<spec_fn(Record) -> Value>,
)
    requires
        s.steps.len() == steps.len(),
        of.len() == steps.len(),
        bys.len() == steps.len(),
        keys.len() == steps.len(),
        forall|n: int|
            0 <= n < steps.len() ==> (#[trigger] s.steps[n]).by == reads_of(w, of[n].by)
                && s.steps[n].condition == says_of(w, of[n].condition),
        forall|n: int|
            0 <= n < steps.len() ==> terms_say(each_of(#[trigger] bys[n]), of[n].by) && are_worth(
                w,
                bys[n],
                keys[n],
            ),
        forall|n: int|
            0 <= n < steps.len() ==> is_asking(
                #[trigger] of[n],
                where_of(
                    time_column(context),
                    tie_column(context),
                    open_named(language, "tiebreaker"@),
                    steps,
                    n,
                ),
            ),
        s.until matches Some((_, terms, _)) ==> terms == reads_of(w, until_terms) && terms_say(
            each_of(until_by),
            until_terms,
        ) && are_worth(w, until_by, until_keys),
        s.order.len() == order_said(context, Place::Last).len(),
        forall|at: Scope| #[trigger]
            (s.order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context))),
        tie_column(context) matches Some(tie) ==> forall|at: Scope| #[trigger]
            (s.order[1].term)(at) == Ok::<Value, Stop>(held(at.row, tie)),
    ensures
        reads(
            s,
            readings(w, s, context, language, steps, keys, until_keys),
            Map::<Text, Record>::empty(),
        ),
{
    let r = readings(w, s, context, language, steps, keys, until_keys);
    assert forall|n: int| 0 <= n < s.steps.len() implies read_as(
        #[trigger] s.steps[n].by,
        r.keys[n],
    ) by {
        assert(terms_say(each_of(bys[n]), of[n].by));
        lemma_read_key(w, bys[n], of[n].by, keys[n]);
    }
    if let Some((_, terms, _)) = s.until {
        lemma_read_key(w, until_by, until_terms, until_keys);
    }
    let terms = s.order.map_values(|b: By| b.term);
    assert forall|j: int, at: Scope| 0 <= j < terms.len() implies #[trigger] (terms[j])(at) == Ok::<
        Value,
        Stop,
    >((r.order[j])(at.row)) by {
        if j == 0 {
            assert((s.order[0].term)(at) == Ok::<Value, Stop>(held(at.row, time_column(context))));
        } else {
            assert(j == 1 && tie_column(context) is Some);
            assert((s.order[1].term)(at) == Ok::<Value, Stop>(
                held(at.row, tie_column(context)->0),
            ));
        }
    }
    assert forall|x: Search, step: int, row: Entry, found: Found|
        x.seq == s && x.slots == slots(s, s.steps.len()) && x.wanted == wanted_of(s) && x.at.of
            == Map::<Text, Record>::empty() && 0 <= step < s.steps.len() implies #[trigger] fits(
        x,
        step,
        row,
        found,
    ) == Ok::<bool, Stop>((r.passes)(step, row, found)) by {
        let asked = where_of(
            time_column(context),
            tie_column(context),
            open_named(language, "tiebreaker"@),
            steps,
            step,
        );
        assert(is_asking(of[step], asked));
        assert(s.steps[step].condition == says_of(w, of[step].condition));
        reveal(opentide_semantics::meaning::says);
        if let Some(holds) = asked {
            let p = of[step].condition->0;
            let here = x.at.part(step as nat).on(row.nth, row.tuple.row);
            let scope = beside(x, here, found);
            assert(holds(w, scope) == holds(w, scope) && tells(w, p, scope, holds(w, scope)));
            reveal(tells);
            assert(alike(scope, scope));
            let other = Search {
                seq: s,
                slots: slots(s, s.steps.len()),
                wanted: wanted_of(s),
                tables: arbitrary(),
                until: arbitrary(),
                broken: arbitrary(),
                run: arbitrary(),
                at: arbitrary(),
            };
            lemma_beside_alike(
                x,
                other,
                here,
                Scope::empty(arbitrary()).on(row.nth, row.tuple.row),
                found,
            );
            lemma_where_alike(
                time_column(context),
                tie_column(context),
                open_named(language, "tiebreaker"@),
                steps,
                step,
                w,
                scope,
                asked_scope(s, row, found),
            );
        }
    }
}

/// Whether a step of the plan asks this of its row, as `is_step_said` has it.
pub open spec fn is_asking(s: means::Step, holds: Option<Holds>) -> bool {
    match holds {
        Some(holds) => s.condition matches Some(p) && forall|w: World, at: Scope| #[trigger]
            holds(w, at) == holds(w, at) && tells(w, p, at, holds(w, at)),
        None => s.condition is None,
    }
}

// What `mirrors` asks beside the tables.
/// The machine of `pick` `pending` takes the sequence.
proof fn lemma_waiting(s: SequenceOf, q: Matched)
    requires
        s.steps.len() == stages(q).len(),
        s.times.len() == stages(q).len(),
        forall|n: int|
            0 <= n < stages(q).len() ==> (#[trigger] s.steps[n]).within is None && s.steps[n].forbid
                == stages(q)[n].missing,
        forall|n: int| 0 <= n < s.times.len() ==> #[trigger] s.times[n] == times(stages(q)[n]),
        exists|n: int| 0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing,
        s.in_order,
        !s.reuse,
        s.pick is Pending,
        s.ties is Pick || s.ties is Apart,
        s.missing is Same || s.missing is Drop,
        !(s.list is Every),
        !s.settled,
        s.order.len() > 0,
    ensures
        is_waiting(s),
{
    let n = choose|n: int| 0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing;
    assert(!s.steps[n].forbid);
}

/// A field of the log is the column of its name.
pub(super) proof fn lemma_field_of(log: Log, name: Text, row: Record)
    ensures
        field_of(log, name, row) == held(row, column_of(name)),
{
    assert(renamed_as(Seq::<(Text, Text)>::empty(), name) == name);
}

/// The order of the machine is the time and then the tiebreaker.
proof fn lemma_ordered(log: Log, s: SequenceOf, r: Readings, context: Context<'_>)
    requires
        log.timestamp == time_field(context),
        log.tiebreaker == match context.tiebreaker {
            Some(name) => Some(name@),
            None => None::<Text>,
        },
        s.order.len() == order_said(context, Place::Last).len(),
        r.order.len() == s.order.len(),
        forall|j: int|
            0 <= j < s.order.len() ==> (#[trigger] s.order[j]).dir is Asc && s.order[j].missing
                == if j == 0 {
                Place::First
            } else {
                Place::Last
            },
        forall|row: Record| #[trigger] (r.order[0])(row) == held(row, time_column(context)),
        tie_column(context) matches Some(tie) ==> forall|row: Record| #[trigger]
            (r.order[1])(row) == held(row, tie),
    ensures
        is_ordered_as(log, s, r),
{
    assert forall|row: Record| #[trigger]
        (r.order[0])(row) == field_of(log, log.timestamp, row) by {
        lemma_field_of(log, log.timestamp, row);
    }
    if let Some(field) = log.tiebreaker {
        assert(s.order[1].missing is Last);
        assert forall|row: Record| #[trigger] (r.order[1])(row) == field_of(log, field, row) by {
            lemma_field_of(log, field, row);
        }
    }
}

/// The node of a sequence is the machine's sequence over the tables of its steps, and it
/// mirrors the query where each table has the events its step reads.
pub proof fn lemma_sequence_mirrors(
    w: World,
    p: means::Plan,
    at: Scope,
    node: Turned,
    until_of: Option<(formal::Json, Seq<Term>)>,
    context: Context<'_>,
    log: Log,
    q: Matched,
    inputs: Seq<formal::Json>,
    bys: Seq<Seq<Term>>,
    tables: Seq<Table>,
    keys: Seq<Seq<spec_fn(Record) -> Value>>,
    until_table: Table,
    until_keys: Seq<spec_fn(Record) -> Value>,
) -> (res: (SequenceOf, Readings))
    requires
// The plan.

        is_sequence_said(p, node, until_of),
        node.order == order_said(context, Place::Last),
        node.within == q.within,
        node.missing matches Some(c) ==> exists|k: MissingKey|
            (k is Same || k is Drop) && c.formal() == #[trigger] k.formal(),
        // Its steps.
        node.steps.len() == stages(q).len(),
        inputs.len() == stages(q).len(),
        bys.len() == stages(q).len(),
        tables.len() == stages(q).len(),
        keys.len() == stages(q).len(),
        forall|n: int, x: means::Step|
            0 <= n < stages(q).len() && #[trigger] says_step(node.steps[n].formal(), x)
                ==> is_step_said(
                x,
                n,
                inputs[n],
                bys[n],
                stages(q)[n].runs,
                stages(q)[n].missing,
                where_of(
                    time_column(context),
                    tie_column(context),
                    open_named(node.language, "tiebreaker"@),
                    stages(q),
                    n,
                ),
            ),
        forall|n: int| 0 <= n < stages(q).len() ==> has_table(w, inputs[n], #[trigger] tables[n]),
        forall|n: int| 0 <= n < stages(q).len() ==> are_worth(w, #[trigger] bys[n], keys[n]),
        // `until`.
        until_of is Some <==> q.until is Some,
        until_of matches Some((input, by)) ==> has_table(w, input, until_table) && are_worth(
            w,
            by,
            until_keys,
        ),
        // The query and its log.
        exists|n: int| 0 <= n < stages(q).len() && !(#[trigger] stages(q)[n]).missing,
        !is_not_said(log, q),
        // `where_of` names steps by `usize`.
        stages(q).len() <= usize::MAX,
        q.within matches Some(within) ==> span_of(within) matches Some(span) && span <= i64::MAX,
        log.timestamp == time_field(context),
        log.tiebreaker == match context.tiebreaker {
            Some(name) => Some(name@),
            None => None::<Text>,
        },
        // Where the module stands.
        at.of == Map::<Text, Record>::empty(),
    ensures
        ({
            let (s, r) = res;
            &&& table(w, p, at) == opentide_semantics::sequence::sequence(
                w.env,
                s,
                w.run.times(),
                at.part(9),
            )
            &&& is_waiting(s)
            &&& reads(s, r, at.of)
            // The steps.
            &&& s.steps.len() == stages(q).len()
            &&& s.times.len() == stages(q).len()
            &&& forall|n: int|
                0 <= n < stages(q).len() ==> {
                    &&& (#[trigger] s.steps[n]).name == name_of_step(n)
                    &&& s.steps[n].table == tables[n]
                    &&& s.steps[n].within is None
                    &&& s.steps[n].edge is None
                    &&& s.steps[n].forbid == stages(q)[n].missing
                    &&& s.steps[n].ties == if stages(q)[n].missing {
                        Some(StepTies::Apart)
                    } else {
                        None
                    }
                    &&& s.times[n] == times(stages(q)[n])
                }
                // The order.
            &&& s.order.len() == order_said(context, Place::Last).len()
            &&& r.order.len() == s.order.len()
            &&& forall|j: int|
                0 <= j < s.order.len() ==> (#[trigger] s.order[j]).dir is Asc && s.order[j].missing
                    == if j == 0 {
                    Place::First
                } else {
                    Place::Last
                }
            &&& forall|row: Record| #[trigger] (r.order[0])(row) == held(row, time_column(context))
            &&& tie_column(context) matches Some(tie) ==> forall|row: Record| #[trigger]
                (r.order[1])(row) == held(row, tie)
            // The options.
            &&& s.in_order
            &&& !s.reuse
            &&& s.ties == if second(w.env, open_named(node.language, "ties"@)) {
                StepTies::Apart
            } else {
                StepTies::Pick
            }
            &&& s.ties is Pick || s.ties is Apart
            &&& s.within == match q.within {
                Some(within) => Some(Value::Duration(span_of(within)->0)),
                None => None,
            }
            &&& s.edge == match q.within {
                Some(_) => Some(Edge::Stays),
                None => None,
            }
            &&& !s.settled
            &&& s.pick is Pending
            &&& node.missing is None ==> s.missing is Same
            &&& forall|k: MissingKey|
                node.missing matches Some(c) && c.formal() == #[trigger] k.formal() ==> s.missing
                    == k
            &&& s.list == if node.missing is Some {
                ListKey::Each
            } else {
                ListKey::Whole
            }
            // `until`.
            &&& q.until is None ==> s.until is None
            &&& q.until is Some ==> (s.until matches Some((rows, _, edges)) && rows == until_table
                && edges is RightOpen)
            // What is read of a row.
            &&& r.keys == keys
            &&& q.until is Some ==> r.until == until_keys
            &&& forall|n: int, row: Entry, found: Found|
                0 <= n < stages(q).len() ==> #[trigger] (r.passes)(n, row, found) == match where_of(
                    time_column(context),
                    tie_column(context),
                    open_named(node.language, "tiebreaker"@),
                    stages(q),
                    n,
                ) {
                    Some(holds) => holds(w, asked_scope(s, row, found)),
                    None => true,
                }
                // And so `mirrors`, but for what the steps' tables hold.
            &&& is_ordered_as(log, s, r)
            &&& passes_as(log, q, s, r)
            &&& {
                &&& forall|n: int|
                    0 <= n < stages(q).len() ==> has_read(
                        log,
                        s,
                        (#[trigger] s.steps[n]).table,
                        r.keys[n],
                        |i: int, key: Seq<Joined>| is_read_by(log, q, n, i, key),
                    )
                &&& s.until matches Some((rows, _, _)) ==> has_read(
                    log,
                    s,
                    rows,
                    r.until,
                    |i: int, key: Seq<Joined>| is_read_by_until(log, q, q.until->0, i, key),
                )
            } ==> mirrors(log, q, s, r)
        }),
{
    let st = stages(q);
    assert(tables.len() == node.steps.len());
    let steps = p->Sequence_steps;
    assert(steps.len() == st.len() && forall|n: int|
        0 <= n < st.len() ==> says_step(node.steps[n].formal(), #[trigger] steps[n])) by {
        let all = each_of(node.steps)->List_0;
        assert(all.len() == node.steps.len());
        assert forall|n: int| 0 <= n < st.len() implies says_step(
            node.steps[n].formal(),
            #[trigger] steps[n],
        ) by {
            assert(says_step(all[n], steps[n]));
        }
    }
    let asked = |n: int|
        where_of(
            time_column(context),
            tie_column(context),
            open_named(node.language, "tiebreaker"@),
            st,
            n,
        );
    assert forall|n: int| 0 <= n < st.len() implies #[trigger] is_step_said(
        steps[n],
        n,
        inputs[n],
        bys[n],
        st[n].runs,
        st[n].missing,
        asked(n),
    ) by {
        assert(says_step(node.steps[n].formal(), steps[n]));
    }
    assert forall|n: int| 0 <= n < node.steps.len() implies {
        &&& (#[trigger] p->Sequence_steps[n]).within is None
        &&& p->Sequence_steps[n].edge is None
    } by {
        assert(is_step_said(steps[n], n, inputs[n], bys[n], st[n].runs, st[n].missing, asked(n)));
    }
    assert forall|n: int, below: Scope| 0 <= n < node.steps.len() implies #[trigger] table(
        w,
        *p->Sequence_steps[n].input,
        below,
    ) == Ok::<Table, Stop>(tables[n]) by {
        assert(is_step_said(steps[n], n, inputs[n], bys[n], st[n].runs, st[n].missing, asked(n)));
        assert(has_table(w, inputs[n], tables[n]));
    }
    let (s, of) = lemma_plan_read(w, p, at, node, until_of, tables, until_table);
    lemma_order_read(w, node.order, context);
    let r = readings(w, s, context, node.language, st, keys, until_keys);
    assert forall|n: int| 0 <= n < st.len() implies {
        &&& (#[trigger] s.steps[n]).name == name_of_step(n)
        &&& s.steps[n].table == tables[n]
        &&& s.steps[n].within is None
        &&& s.steps[n].edge is None
        &&& s.steps[n].forbid == st[n].missing
        &&& s.steps[n].ties == if st[n].missing {
            Some(StepTies::Apart)
        } else {
            None
        }
        &&& s.times[n] == times(st[n])
        &&& s.steps[n].by == reads_of(w, of[n].by)
        &&& s.steps[n].condition == says_of(w, of[n].condition)
    } by {
        assert(is_step_said(steps[n], n, inputs[n], bys[n], st[n].runs, st[n].missing, asked(n)));
        assert(s.times[n] == often(w.env, of[n].times));
    }
    assert forall|n: int| 0 <= n < s.times.len() implies #[trigger] s.times[n] == times(st[n]) by {
        assert(s.steps[n].forbid == st[n].missing);
    }
    assert forall|n: int| 0 <= n < st.len() implies terms_say(each_of(#[trigger] bys[n]), of[n].by)
        && are_worth(w, bys[n], keys[n]) by {
        assert(is_step_said(steps[n], n, inputs[n], bys[n], st[n].runs, st[n].missing, asked(n)));
    }
    assert forall|n: int| 0 <= n < st.len() implies is_asking(#[trigger] of[n], asked(n)) by {
        assert(is_step_said(steps[n], n, inputs[n], bys[n], st[n].runs, st[n].missing, asked(n)));
    }
    let (until_by, until_terms) = match (until_of, p->Sequence_until) {
        (Some((_, by)), Some(u)) => (by, u.by),
        _ => (Seq::empty(), Seq::empty()),
    };
    lemma_readings(
        w,
        s,
        of,
        context,
        node.language,
        st,
        bys,
        keys,
        until_by,
        until_terms,
        until_keys,
    );
    assert(node.order == order_said(context, Place::Last));
    assert(order_said(context, Place::Last).len() > 0);
    lemma_waiting(s, q);
    assert forall|row: Record| #[trigger] (r.order[0])(row) == held(row, time_column(context)) by {}
    if let Some(tie) = tie_column(context) {
        assert forall|row: Record| #[trigger] (r.order[1])(row) == held(row, tie) by {}
    }
    lemma_ordered(log, s, r, context);
    assert(stand_alike(s, q));
    lemma_passes(
        w,
        log,
        q,
        s,
        r,
        time_column(context),
        tie_column(context),
        open_named(node.language, "tiebreaker"@),
    );
    (s, r)
}

} // verus!
