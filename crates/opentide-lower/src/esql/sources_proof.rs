//! `FROM`, `TS` and `ROW`: that the first table of a query is what `stages::from_command`
//! and `stages::row_command` start from, and that it is tidy
//! ([`tidy`](super::columns_proof::tidy)), which each command after it asks of its input
//! and says of its output.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::{Field, Source};
use opentide_semantics::env::{Event, Scope, Stop, Table, Tuple, is_order};
use opentide_semantics::equation::{source_is, values_is};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::keys::{first_in, last_in};
use opentide_semantics::meaning::{World, reached, table, terms, written};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{event_row, named, stored as stored_fields};
use opentide_semantics::value::{Record, Text, Value, holds, over, own, value_at};
use opentide_semantics::words::Clock;
use vstd::prelude::*;

use super::chained_proof::{fields_flat, lemma_cols_apart, lemma_eval_turned, stood, tidied};
use super::columns_proof::{
    apart, cols_stand, flat, flat_row, known_to, lemma_doubled_one, lemma_flat_reads,
    lemma_place_named, lemma_sort_own, lemma_unsorted_at, lemma_with_flat, no_other, row_stands,
    seen, stands_for, tidy, tidy_row,
};
use super::evaluated_proof::{chained, cols_at, covers_eval, eval_given, eval_ok, eval_static};
use super::expr::Lower;
use super::fits::{cols_of, said_single, singles_hold};
use super::flags_proof::{any_asks, any_flat, any_static, says_flags};
use super::meaning::{Column, Columns, read, stored};
use super::sorted_proof::{allowed, in_turn, sort_column, turned, unsorted};
use super::staged::{How, events_seen, gives, gives_so, in_window, is_read};
use super::stages::{
    Flow, Told, asked, closed, ecs_index, from_command, indexed, metadata_columns, of_events,
    picks, read_row, rearranged, source_columns,
};
use super::value::{Ty, doubled};
use crate::form::Term;
use crate::made::nodes::{each_row, is_node, lemma_values_says};
use crate::made::{dressed, each, lemma_dressed_plan, says_plan};
use crate::told::plans::lemma_node;

macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// What a FROM is told -----------------------------------------------------------------
/// Texts of a query.
pub(super) open spec fn metadata_of(of: Seq<String>) -> Seq<Text> {
    of.map_values(|s: String| s@)
}

/// Metadata that each event of a module has.
pub(super) open spec fn plain_metadata(name: Text) -> bool {
    name == "_id"@ || name == "_index"@
}

/// Whether a source is of indices alone, with no other metadata.
pub(super) open spec fn is_plain(of: Source) -> bool {
    is_indexed(of) && of.subqueries@.len() == 0
}

/// Whether a source names indices, with no other metadata. It may have subqueries beside them.
pub(super) open spec fn is_indexed(of: Source) -> bool {
    &&& of.indices@.len() > 0
    &&& forall|j: int| 0 <= j < of.metadata@.len() ==> plain_metadata((#[trigger] of.metadata@[j])@)
}

/// Whether the lowering says of the indices that they hold ECS documents where they do.
pub(super) open spec fn says_ecs(of: Source, ecs: bool) -> bool {
    ecs == (forall|i: int|
        0 <= i < of.indices@.len() ==> ecs_index(#[trigger] metadata_of(of.indices@)[i]))
}

/// The columns after it, as the lowering has them: the time of an event is a column like
/// another.
pub(super) open spec fn from_columns(asked: Seq<Text>, ecs: bool) -> Columns {
    let time = Map::<Text, Column>::empty().insert(
        "@timestamp"@,
        Column { stored: "$time"@, ty: Ty::Time, single: true },
    );
    let id = if asked.contains("_id"@) {
        time.insert("_id"@, Column { stored: "$id"@, ty: Ty::Text, single: true })
    } else {
        time
    };
    Columns {
        known: if asked.contains("_index"@) {
            id.insert("_index"@, Column { stored: "$source"@, ty: Ty::Text, single: true })
        } else {
            id
        },
        open: true,
        ecs,
        clock: false,
    }
}

/// What the documents of an index are: each field by its whole name, no object, and none
/// with the name of the event's time or of a piece of metadata, which are no fields of a
/// document (Elasticsearch refuses one named `_id` or `_index`; `@timestamp` is the time
/// of the event).
pub(super) open spec fn event_ok(v: Event) -> bool {
    &&& flat_row(v.fields)
    &&& forall|i: int|
        0 <= i < v.fields.len() ==> {
            let name = (#[trigger] v.fields[i]).0;
            name != doubled("@timestamp"@) && name != doubled("_id"@) && name != doubled("_index"@)
        }
}

/// Whether each event of the run is so.
pub(super) open spec fn events_ok(t: Told) -> bool {
    forall|i: int| 0 <= i < t.events.len() ==> event_ok(#[trigger] t.events[i])
}

/// `FROM` or `TS` of indices, as [`from_command`] says it, up to how a column is stored.
pub(super) open spec fn from_may(t: Told, of: Source) -> spec_fn(Flow) -> bool {
    |f: Flow|
        exists|meant: Flow| #[trigger]
            from_command(t, of, Seq::empty(), meant) && stands_for(meant, f)
}

// The columns ---------------------------------------------------------------------------
/// The module's own columns of an event are apart from every name and each other.
proof fn lemma_own_names()
    ensures
        own("$time"@) && own("$arrived"@) && own("$id"@) && own("$source"@),
        !sort_column("$time"@) && !sort_column("$id"@) && !sort_column("$source"@),
        "$time"@ != "$arrived"@ && "$time"@ != "$id"@ && "$time"@ != "$source"@,
        "$id"@ != "$arrived"@ && "$id"@ != "$source"@ && "$source"@ != "$arrived"@,
        "@timestamp"@ != "_id"@ && "@timestamp"@ != "_index"@ && "_id"@ != "_index"@,
{
    letters!["$time" "$arrived" "$id" "$source" "$sort." "@timestamp" "_id" "_index"];
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    assert("$sort."@[1] == 's' && "$sort."@[3] == 'r' && "$source"@[3] == 'u');
    assert("@timestamp"@[0] == '@' && "_id"@[0] == '_' && "_index"@[0] == '_');
    assert("_id"@.len() == 3 && "_index"@.len() == 6);
    if sort_column("$time"@) {
        assert("$time"@[1] == "$sort."@[1]);
    }
    if sort_column("$id"@) {
        assert("$id"@.len() >= 6);
    }
    if sort_column("$source"@) {
        assert("$source"@[3] == "$sort."@[3]);
    }
}

/// The columns are apart, and are those of the query.
#[verifier::spinoff_prover]
proof fn lemma_from_columns(of: Source, ecs: bool)
    requires
        is_indexed(of),
        says_ecs(of, ecs),
    ensures
        apart(from_columns(metadata_of(of.metadata@), ecs)),
        cols_stand(
            source_columns(metadata_of(of.indices@), metadata_of(of.metadata@)),
            from_columns(metadata_of(of.metadata@), ecs),
        ),
        forall|name: Text| #[trigger]
            stored(from_columns(metadata_of(of.metadata@), ecs), name) == stored(
                source_columns(metadata_of(of.indices@), metadata_of(of.metadata@)),
                name,
            ),
{
    lemma_own_names();
    let asked = metadata_of(of.metadata@);
    let after = from_columns(asked, ecs);
    let meant = source_columns(metadata_of(of.indices@), asked);
    assert(meant.ecs == ecs) by {
        let all = metadata_of(of.indices@);
        assert(all.len() == of.indices@.len());
    }
    assert forall|name: Text| #[trigger] asked.contains(name) implies plain_metadata(name) by {
        let j = asked.index_of(name);
        assert(plain_metadata(of.metadata@[j]@));
    }
    assert forall|name: Text| #[trigger]
        meant.known.contains_key(name) <==> asked.contains(name) by {}
    assert forall|name: Text| #[trigger] stored(after, name) == stored(meant, name) by {
        assert(meant.known.contains_key(name) <==> asked.contains(name));
    }
    assert forall|name: Text| #[trigger] known_to(after, name) implies super::fits::named_type(
        meant,
        name,
    ) == super::fits::named_type(after, name) && said_single(meant, name) == said_single(
        after,
        name,
    ) by {
        assert(meant.known.contains_key(name) <==> asked.contains(name));
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_doubled_one(a, b);
        lemma_sort_own(doubled(a));
        lemma_sort_own(doubled(b));
    }
}

// The rows ------------------------------------------------------------------------------
/// The fields that a row has are some of the event's.
proof fn lemma_fields_of(fields: Record)
    ensures
        forall|k: int|
            0 <= k < stored_fields(fields).len() ==> exists|i: int|
                0 <= i < fields.len() && #[trigger] fields[i] == #[trigger] stored_fields(
                    fields,
                )[k],
    decreases fields.len(),
{
    reveal(Seq::filter);
    if fields.len() > 0 {
        let rest = fields.drop_last();
        lemma_fields_of(rest);
        let (a, all) = (stored_fields(rest), stored_fields(fields));
        assert forall|k: int| 0 <= k < all.len() implies exists|i: int|
            0 <= i < fields.len() && #[trigger] fields[i] == #[trigger] all[k] by {
            if k < a.len() {
                assert(all[k] == a[k]);
                let i = choose|i: int| 0 <= i < rest.len() && #[trigger] rest[i] == a[k];
                assert(fields[i] == all[k]);
            } else {
                assert(fields[fields.len() - 1] == all[k]);
            }
        }
    }
}

/// What the row of an event holds.
#[verifier::spinoff_prover]
proof fn lemma_event_at(v: Event)
    requires
        event_ok(v),
    ensures
        flat_row(event_row(v)),
        value_at(event_row(v), "$time"@) == Value::Time(v.time),
        value_at(event_row(v), "$id"@) == Value::Str(v.id),
        value_at(event_row(v), "$source"@) == Value::Str(v.source),
        value_at(event_row(v), doubled("@timestamp"@)) is Missing,
        value_at(event_row(v), doubled("_id"@)) is Missing,
        value_at(event_row(v), doubled("_index"@)) is Missing,
{
    use opentide_semantics::value::with;

    lemma_own_names();
    let base = stored_fields(v.fields);
    lemma_fields_of(v.fields);
    assert forall|k: int| 0 <= k < base.len() implies flat((#[trigger] base[k]).1) && base[k].0
        != doubled("@timestamp"@) && base[k].0 != doubled("_id"@) && base[k].0 != doubled(
        "_index"@,
    ) by {
        let i = choose|i: int| 0 <= i < v.fields.len() && #[trigger] v.fields[i] == base[k];
        assert(flat(v.fields[i].1));
    }
    let one = with(base, "$time"@, Value::Time(v.time));
    let two = with(one, "$arrived"@, Value::Time(v.arrived));
    let three = with(two, "$id"@, Value::Str(v.id));
    lemma_with_flat(base, "$time"@, Value::Time(v.time));
    lemma_with_flat(one, "$arrived"@, Value::Time(v.arrived));
    lemma_with_flat(two, "$id"@, Value::Str(v.id));
    lemma_with_flat(three, "$source"@, Value::Str(v.source));
    lemma_event_with(v, "$time"@);
    lemma_event_with(v, "$id"@);
    lemma_event_with(v, "$source"@);
    lemma_event_with(v, doubled("@timestamp"@));
    lemma_event_with(v, doubled("_id"@));
    lemma_event_with(v, doubled("_index"@));
    lemma_sort_own(doubled("@timestamp"@));
    lemma_sort_own(doubled("_id"@));
    lemma_sort_own(doubled("_index"@));
    lemma_place_named(base, doubled("@timestamp"@));
    lemma_place_named(base, doubled("_id"@));
    lemma_place_named(base, doubled("_index"@));
}

/// What it holds of any name.
proof fn lemma_event_with(v: Event, s: Text)
    ensures
        value_at(event_row(v), s) == if s == "$source"@ {
            Value::Str(v.source)
        } else if s == "$id"@ {
            Value::Str(v.id)
        } else if s == "$arrived"@ {
            Value::Time(v.arrived)
        } else if s == "$time"@ {
            Value::Time(v.time)
        } else {
            value_at(stored_fields(v.fields), s)
        },
{
    use opentide_semantics::value::with;

    let base = stored_fields(v.fields);
    let one = with(base, "$time"@, Value::Time(v.time));
    let two = with(one, "$arrived"@, Value::Time(v.arrived));
    let three = with(two, "$id"@, Value::Str(v.id));
    lemma_with(base, "$time"@, Value::Time(v.time), s);
    lemma_with(one, "$arrived"@, Value::Time(v.arrived), s);
    lemma_with(two, "$id"@, Value::Str(v.id), s);
    lemma_with(three, "$source"@, Value::Str(v.source), s);
}

/// The row of an event is tidy, holds no list where none is said to be, and reads as the
/// query's.
#[verifier::spinoff_prover]
proof fn lemma_event_row(t: Told, of: Source, ecs: bool, v: Event)
    requires
        is_indexed(of),
        says_ecs(of, ecs),
        event_ok(v),
    ensures
        ({
            let after = from_columns(metadata_of(of.metadata@), ecs);
            let meant = source_columns(metadata_of(of.indices@), metadata_of(of.metadata@));
            &&& tidy_row(after, event_row(v))
            &&& singles_hold(asked(t, after, event_row(v)))
            &&& row_stands(meant, event_row(v), after, unsorted(event_row(v)))
        }),
{
    let after = from_columns(metadata_of(of.metadata@), ecs);
    let meant = source_columns(metadata_of(of.indices@), metadata_of(of.metadata@));
    let row = event_row(v);
    lemma_own_names();
    lemma_event_at(v);
    lemma_from_columns(of, ecs);
    assert forall|name: Text|
        !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
        row,
        #[trigger] doubled(name),
    ) is Missing by {
        assert(after.known.contains_key(name));
    }
    assert forall|name: Text| #[trigger]
        known_to(after, name) && seen(meant, row, name) == seen(after, unsorted(row), name)
            || !known_to(after, name) && value_at(unsorted(row), doubled(name)) is Missing by {
        super::columns_proof::lemma_stored_kinds(after, name);
        lemma_unsorted_at(row, stored(after, name));
        assert(stored(after, name) == stored(meant, name));
    }
    assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
        asked(t, after, row),
        name,
    ) is List) by {
        lemma_flat_reads(row, stored(after, name));
    }
}

/// A filter of what a filter leaves is one filter of both.
proof fn lemma_filter_twice(
    of: Seq<Event>,
    a: spec_fn(Event) -> bool,
    b: spec_fn(Event) -> bool,
    both: spec_fn(Event) -> bool,
)
    requires
        forall|v: Event| #[trigger] both(v) == (a(v) && b(v)),
    ensures
        of.filter(a).filter(b) == of.filter(both),
        forall|i: int|
            0 <= i < of.filter(both).len() ==> of.filter(a).contains(#[trigger] of.filter(both)[i]),
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let (rest, last) = (of.drop_last(), of.last());
        lemma_filter_twice(rest, a, b, both);
        let less = rest.filter(a);
        assert(both(last) == (a(last) && b(last)));
        assert(less.push(last).drop_last() =~= less);
        assert forall|i: int| 0 <= i < of.filter(both).len() implies of.filter(a).contains(
            #[trigger] of.filter(both)[i],
        ) by {
            let x = of.filter(both)[i];
            if i < rest.filter(both).len() {
                assert(x == rest.filter(both)[i]);
                let j = less.index_of(x);
                assert(less.contains(x));
                assert(of.filter(a)[j] == x);
            } else {
                assert(of.filter(a)[less.len() as int] == x);
            }
        }
    }
}

/// Metadata that each event has adds nothing to its row.
proof fn lemma_read_row(t: Told, names: Seq<Text>, row: Record)
    requires
        forall|j: int| 0 <= j < names.len() ==> plain_metadata(#[trigger] names[j]),
    ensures
        read_row(t, names, row) == row,
    decreases names.len(),
{
    if names.len() > 0 {
        assert(plain_metadata(names[names.len() - 1]));
        assert forall|j: int| 0 <= j < names.drop_last().len() implies plain_metadata(
            #[trigger] names.drop_last()[j],
        ) by {
            assert(names.drop_last()[j] == names[j]);
        }
        lemma_read_row(t, names.drop_last(), row);
    }
}

/// The rows of a source: one for each event that the query names.
#[verifier::spinoff_prover]
proof fn lemma_source_rows(p: means::Plan, w: World, at: Scope, h: How, of: Source)
    requires
        is_read(h, w),
        p matches means::Plan::Source { names, clock, window } && names == metadata_of(of.indices@)
            && clock == means::Choice::Set(Clock::Time) && window is Run,
    ensures
        ({
            let chosen = h.t.events.filter(|v: Event| named(metadata_of(of.indices@), v.source));
            &&& table(w, p, at) == Ok::<Table, Stop>(
                chosen.map_values(|v: Event| Tuple { row: event_row(v), behind: set![v.id] }),
            )
            &&& forall|i: int| 0 <= i < chosen.len() ==> h.t.events.contains(#[trigger] chosen[i])
        }),
{
    let all = metadata_of(of.indices@);
    let mine = |v: Event| named(all, v.source);
    source_is(w, p, at);
    reveal(reached);
    let (from, to, edges) = (
        opentide_semantics::meaning::time_or_missing(w.run.start),
        opentide_semantics::meaning::time_or_missing(w.run.end),
        w.run.edges,
    );
    let read = |v: Event|
        {
            let at = if Clock::Time is Time {
                v.time
            } else {
                v.arrived
            };
            &&& named(all, v.source)
            &&& match opentide_semantics::value::one(from) {
                Value::Time(t) => t < at || (t == at && first_in(edges)),
                _ => true,
            }
            &&& match opentide_semantics::value::one(to) {
                Value::Time(t) => at < t || (t == at && last_in(edges)),
                _ => true,
            }
        };
    lemma_filter_twice(w.run.events, in_window(w.run), mine, read);
    let rows = w.run.events.filter(read).map_values(
        |v: Event| Tuple { row: event_row(v), behind: Set::empty().insert(v.id) },
    );
    let same = opentide_semantics::nodes::source(w.run.events, all, Clock::Time, from, to, edges);
    let chosen = h.t.events.filter(mine);
    assert(same =~= chosen.map_values(|v: Event| Tuple { row: event_row(v), behind: set![v.id] }));
}

/// What `FROM` gives, and that it is tidy.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_from(node: Json, r: Json, h: How, of: Source, ecs: bool)
    requires
        is_indexed(of),
        says_ecs(of, ecs),
        events_ok(h.t),
        dressed(r, node),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> (p matches means::Plan::Source { names, clock, window } && names
                == of.indices@.map_values(|n: String| n@) && clock == means::Choice::Set(
                Clock::Time,
            ) && window is Run),
    ensures
        gives(
            r,
            h,
            from_columns(metadata_of(of.metadata@), ecs),
            of.is_series,
            turned(Seq::empty(), from_may(h.t, of)),
        ),
        tidy(r, h, from_columns(metadata_of(of.metadata@), ecs)),
{
    hide(row_stands);
    hide(singles_hold);
    hide(tidy_row);
    hide(unsorted);
    hide(event_row);
    let after = from_columns(metadata_of(of.metadata@), ecs);
    let (indices, metadata) = (metadata_of(of.indices@), metadata_of(of.metadata@));
    let meant = source_columns(indices, metadata);
    let may = turned(Seq::empty(), from_may(h.t, of));
    let of_event = |v: Event| Tuple { row: event_row(v), behind: set![v.id] };
    lemma_from_columns(of, ecs);
    assert(of.indices@.map_values(|n: String| n@) =~= indices);
    assert(of.indices@.map_values(|s: String| s@) =~= indices);
    assert(of.metadata@.map_values(|s: String| s@) =~= metadata);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(r, p) && is_read(h, w) implies {
        &&& table(w, p, at) matches Ok(rows)
        &&& forall|k: int|
            0 <= k < rows.len() ==> tidy_row(after, (#[trigger] rows[k]).row) && singles_hold(
                asked(h.t, after, rows[k].row),
            )
        &&& may(Flow { cols: after, rows, series: of.is_series })
    } by {
        lemma_dressed_plan(r, node, p);
        lemma_source_rows(p, w, at, h, of);
        let chosen = h.t.events.filter(|v: Event| named(indices, v.source));
        let rows = chosen.map_values(of_event);
        assert(table(w, p, at) == Ok::<Table, Stop>(rows));
        assert forall|k: int| 0 <= k < rows.len() implies tidy_row(after, (#[trigger] rows[k]).row)
            && singles_hold(asked(h.t, after, rows[k].row)) && row_stands(
            meant,
            rows[k].row,
            after,
            unsorted(rows[k].row),
        ) by {
            assert(h.t.events.contains(chosen[k]));
            assert(event_ok(h.t.events[h.t.events.index_of(chosen[k])]));
            lemma_event_row(h.t, of, ecs, chosen[k]);
        }
        let last = Flow { cols: after, rows, series: of.is_series };
        assert forall|found: Seq<int>| #[trigger]
            allowed(Seq::empty(), rows, found) implies from_may(h.t, of)(
            Flow { rows: in_turn(rows, found), ..last },
        ) by {
            let main = Seq::new(found.len(), |i: int| rows[found[i]]);
            let all = chosen.map_values(
                |v: Event| Tuple { row: read_row(h.t, metadata, event_row(v)), behind: set![v.id] },
            );
            assert(all =~= rows) by {
                assert forall|k: int| 0 <= k < rows.len() implies all[k] == rows[k] by {
                    assert forall|j: int| 0 <= j < metadata.len() implies plain_metadata(
                        #[trigger] metadata[j],
                    ) by {
                        assert(plain_metadata(of.metadata@[j]@));
                    }
                    lemma_read_row(h.t, metadata, event_row(chosen[k]));
                }
            }
            assert(picks(all, main, found));
            assert(rearranged(all, main));
            assert(indexed(h.t, indices, metadata, main));
            let said = Flow { cols: meant, rows: main, series: of.is_series };
            assert(from_command(h.t, of, Seq::empty(), said));
            let turn = Flow { rows: in_turn(rows, found), ..last };
            assert(stands_for(said, turn)) by {
                assert forall|i: int| 0 <= i < said.rows.len() implies (
                #[trigger] said.rows[i]).behind == turn.rows[i].behind && row_stands(
                    meant,
                    said.rows[i].row,
                    after,
                    turn.rows[i].row,
                ) by {
                    assert(0 <= found[i] < rows.len());
                    assert(rows[found[i]] == rows[found[i]]);
                }
            }
        }
    }
    reveal(gives);
    reveal(tidy);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(r, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        after,
        of.is_series,
        may,
    ) by {
        assert(table(w, p, at) is Ok);
    }
}

// ROW -----------------------------------------------------------------------------------
/// The one row that the fields of a `ROW` are set in: empty, with no event behind it.
pub(super) open spec fn one_row() -> Table {
    seq![Tuple { row: Seq::empty(), behind: Set::empty() }]
}

/// The table that they start from, as [`row_command`](super::stages::row_command) has it.
pub(super) open spec fn row_start() -> spec_fn(Flow) -> bool {
    |f: Flow| f == (Flow { cols: closed(Map::empty()), rows: one_row(), series: false })
}

/// What is asked of the fields of a `ROW` and of the engine: what an `EVAL` of the one empty
/// row asks, whichever fields are said to hold no list.
pub(super) open spec fn row_ready(t: Told, fields: Seq<Field>) -> bool {
    let none = closed(Map::empty());
    &&& any_static(t, none, fields)
    &&& any_asks(t, none, fields, one_row())
    &&& any_flat(t, none, fields)
}

/// What [`Lower::source`] says of a `ROW`: its plan gives the one row with each field set,
/// where the fields are proved and what they ask of the engine holds.
pub(super) open spec fn made_of_row(
    before: Lower<'_>,
    after: Lower<'_>,
    fields: Seq<Field>,
    flags: Seq<bool>,
    made: Json,
) -> bool {
    flags.len() == fields.len() && forall|h: How|
        #![trigger eval_given(h, before, fields)]
        eval_given(h, before, fields) && row_ready(h.t, fields) ==> {
            let more = How { t: h.t, named: after.s.named() };
            &&& gives(
                made,
                more,
                cols_of(after.env),
                false,
                turned(Seq::empty(), stood(row_start(), h.t, fields, flags, fields.len())),
            )
            &&& tidy(made, more, cols_of(after.env))
        }
}

/// What is made of the one row, field by field, is made of a tidy table in any order.
proof fn lemma_row_chained(t: Told, fields: Seq<Field>, flags: Seq<bool>, n: nat, f: Flow)
    requires
        chained(row_start(), t, fields, flags, n)(f),
    ensures
        chained(
            tidied(turned(Seq::empty(), row_start()), closed(Map::empty())),
            t,
            fields,
            flags,
            n,
        )(f),
    decreases n,
{
    let none = closed(Map::empty());
    let first = tidied(turned(Seq::empty(), row_start()), none);
    if n == 0 || n > fields.len() || n > flags.len() {
        assert(tidy_row(none, f.rows[0].row)) by {
            lemma_empty_tidy();
        }
        assert forall|found: Seq<int>| #[trigger]
            allowed(Seq::empty(), f.rows, found) implies row_start()(
            Flow { rows: in_turn(f.rows, found), ..f },
        ) by {
            assert(found.len() == 1 && found[0] == 0);
            assert(unsorted(f.rows[0].row) =~= Seq::empty());
            assert(in_turn(f.rows, found) =~= one_row());
        }
    } else {
        let step = super::evaluated_proof::field_step(
            t,
            super::evaluated_proof::named_by(t, fields[n - 1]),
            fields[n - 1].value,
            flags[n - 1],
        );
        let before = choose|before: Flow| #[trigger]
            chained(row_start(), t, fields, flags, (n - 1) as nat)(before) && step(before, f);
        lemma_row_chained(t, fields, flags, (n - 1) as nat, before);
    }
}

/// A row of nothing is tidy.
proof fn lemma_empty_tidy()
    ensures
        tidy_row(closed(Map::empty()), Seq::empty()),
{
}

/// The columns of nothing are stored apart.
proof fn lemma_empty_apart()
    ensures
        apart(closed(Map::empty())),
{
    let none = closed(Map::empty());
    assert forall|a: Text, b: Text| #[trigger]
        stored(none, a) == #[trigger] stored(none, b) implies a == b by {
        super::columns_proof::lemma_doubled_one(a, b);
    }
}

/// Of a plan that nothing reads everything is so.
proof fn lemma_read_nowhere(j: Json, h: How, cols: Columns, may: spec_fn(Flow) -> bool)
    requires
        forall|w: World| !is_read(h, w),
        apart(cols),
    ensures
        gives(j, h, cols, false, may),
        tidy(j, h, cols),
{
    reveal(gives);
    reveal(tidy);
}

/// The one row is as its columns, which are none, say.
proof fn lemma_row_well(t: Told)
    ensures
        super::flags_proof::holds_well(t, closed(Map::empty()), one_row()),
{
    lemma_empty_tidy();
    assert forall|j: int| 0 <= j < one_row().len() implies singles_hold(
        asked(t, closed(Map::empty()), (#[trigger] one_row()[j]).row),
    ) by {}
}

/// The plan of a `ROW`, from what the lowering of its fields says: the row is tidy.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_made_of_row(
    before: Lower<'_>,
    after: Lower<'_>,
    fields: Seq<Field>,
    flags: Seq<bool>,
    made: Json,
)
    requires
        flags.len() == fields.len(),
        says_flags(before, fields, flags),
        cols_of(before.env) == closed(Map::empty()),
        before.s.named().is_prefix_of(after.s.named()),
        forall|h: How|
            eval_given(h, before, fields) && #[trigger] eval_static(
                h.t,
                closed(Map::empty()),
                fields,
                flags,
            ) ==> cols_of(after.env) == cols_at(
                h.t,
                closed(Map::empty()),
                fields,
                flags,
                fields.len(),
            ),
        forall|h: How|
            #![trigger eval_static(h.t, closed(Map::empty()), fields, flags)]
            eval_given(h, before, fields) && eval_static(h.t, closed(Map::empty()), fields, flags)
                && eval_ok(h.t, closed(Map::empty()), fields, flags, one_row()) ==> cols_of(
                after.env,
            ) == cols_at(h.t, closed(Map::empty()), fields, flags, fields.len()) && gives(
                made,
                How { t: h.t, named: after.s.named() },
                cols_of(after.env),
                false,
                chained(row_start(), h.t, fields, flags, fields.len()),
            ),
    ensures
        made_of_row(before, after, fields, flags, made),
{
    hide(eval_static);
    hide(eval_ok);
    hide(any_asks);
    hide(any_static);
    hide(any_flat);
    hide(fields_flat);
    hide(cols_at);
    hide(chained);
    hide(stood);
    hide(apart);
    hide(super::flags_proof::holds_well);
    let none = closed(Map::empty());
    let n = fields.len();
    assert forall|h: How|
        #![trigger eval_given(h, before, fields)]
        eval_given(h, before, fields) && row_ready(h.t, fields) implies {
        let more = How { t: h.t, named: after.s.named() };
        &&& gives(
            made,
            more,
            cols_of(after.env),
            false,
            turned(Seq::empty(), stood(row_start(), h.t, fields, flags, n)),
        )
        &&& tidy(made, more, cols_of(after.env))
    } by {
        let more = How { t: h.t, named: after.s.named() };
        assert(eval_static(h.t, none, fields, flags)) by {
            reveal(any_static);
        }
        assert(fields_flat(h.t, none, fields, flags)) by {
            reveal(any_flat);
        }
        assert(cols_of(after.env) == cols_at(h.t, none, fields, flags, n));
        if !(exists|w: World| #[trigger] is_read(h, w)) {
            assert forall|w: World| is_read(more, w) implies false by {
                super::staged::lemma_read_less(h, more, w);
            }
            lemma_empty_apart();
            lemma_cols_apart(h.t, none, fields, flags, n);
            lemma_read_nowhere(
                made,
                more,
                cols_of(after.env),
                turned(Seq::empty(), stood(row_start(), h.t, fields, flags, n)),
            );
        } else {
            lemma_row_well(h.t);
            lemma_empty_apart();
            assert(super::flags_proof::eval_asks(h, none, fields, one_row()));
            let (had, less) = (
                chained(row_start(), h.t, fields, flags, n),
                chained(tidied(turned(Seq::empty(), row_start()), none), h.t, fields, flags, n),
            );
            assert forall|f: Flow| #[trigger] had(f) implies less(f) by {
                lemma_row_chained(h.t, fields, flags, n, f);
            }
            super::sorted_proof::lemma_gives_weaker(
                made,
                more,
                cols_of(after.env),
                false,
                had,
                less,
            );
            lemma_empty_apart();
            lemma_eval_turned(made, more, none, fields, flags, false, Seq::empty(), row_start());
        }
    }
}

/// Whether a plan is written as these rows.
pub(super) open spec fn writes_rows(j: Json, columns: Seq<String>, rows: Seq<Vec<Term>>) -> bool {
    is_node(j, "values"@, seq![("columns"@, each(columns)), ("rows"@, each_row(rows))])
}

/// Whether a plan is written as one row of no column.
pub(super) open spec fn is_one_row(j: Json) -> bool {
    exists|columns: Seq<String>, rows: Seq<Vec<Term>>|
        columns.len() == 0 && rows.len() == 1 && rows[0]@.len() == 0 && #[trigger] writes_rows(
            j,
            columns,
            rows,
        )
}

/// Its table.
#[verifier::spinoff_prover]
proof fn lemma_one_row(j: Json, p: means::Plan, w: World, at: Scope)
    requires
        is_one_row(j),
        says_plan(j, p),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(one_row()),
{
    letters!["node" "columns" "rows"];
    let (columns, rows) = choose|columns: Seq<String>, rows: Seq<Vec<Term>>|
        columns.len() == 0 && rows.len() == 1 && rows[0]@.len() == 0 && #[trigger] writes_rows(
            j,
            columns,
            rows,
        );
    let of = seq![("columns"@, each(columns)), ("rows"@, each_row(rows))];
    lemma_node(j, "values"@, of);
    assert(of[0].0 == "columns"@ && of[1].0 == "rows"@);
    lemma_values_says(j, p);
    let (names, all) = (p->Values_columns, p->Values_rows);
    assert(each_row(rows)->List_0[0] == each(rows[0]@));
    assert(all.len() == 1 && all[0].len() == 0);
    assert(names.len() == 0);
    values_is(w, p, at);
    reveal(written);
    reveal_with_fuel(opentide_semantics::env::each_row, 3);
    reveal(terms);
    let made = table(w, p, at);
    assert(terms(w, all[0], at.part(9).part(0)) is Ok);
    let row = over(
        Seq::empty(),
        Seq::new(names.len(), |c: int| (names[c], terms(w, all[0], at.part(9).part(0))->Ok_0[c])),
    );
    assert(row =~= Seq::empty());
    assert(made->Ok_0 =~= one_row());
}

/// It gives that row, and is tidy.
pub(super) proof fn lemma_gives_row(j: Json, h: How)
    requires
        is_one_row(j),
    ensures
        gives(j, h, closed(Map::empty()), false, row_start()),
        gives(j, h, closed(Map::empty()), false, turned(Seq::empty(), row_start())),
        tidy(j, h, closed(Map::empty())),
{
    reveal(gives);
    reveal(tidy);
    let cols = closed(Map::empty());
    let none: Record = Seq::empty();
    assert(apart(cols)) by {
        assert forall|a: Text, b: Text| #[trigger]
            stored(cols, a) == #[trigger] stored(cols, b) implies a == b by {
            lemma_doubled_one(a, b);
        }
    }
    assert(!holds(none, Seq::empty()));
    assert(unsorted(none) =~= none) by {
        reveal(Seq::filter);
    }
    assert(turned(Seq::empty(), row_start())(Flow { cols, rows: one_row(), series: false })) by {
        assert forall|found: Seq<int>| #[trigger]
            allowed(Seq::empty(), one_row(), found) implies in_turn(one_row(), found)
            == one_row() by {
            assert(found[0] == 0);
            assert(in_turn(one_row(), found) =~= one_row());
        }
    }
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies table(w, p, at) == Ok::<Table, Stop>(
        one_row(),
    ) by {
        lemma_one_row(j, p, w, at);
    }
}

/// What the fields agree on of that row, they agree on of each that it gives.
pub(super) proof fn lemma_row_covers(j: Json, h: How, fields: Seq<Field>, flags: Seq<bool>)
    requires
        is_one_row(j),
        eval_ok(h.t, closed(Map::empty()), fields, flags, one_row()),
    ensures
        covers_eval(j, h, closed(Map::empty()), fields, flags),
{
    reveal(covers_eval);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) implies table(w, p, at) == Ok::<Table, Stop>(
        one_row(),
    ) by {
        lemma_one_row(j, p, w, at);
    }
}

} // verus!
