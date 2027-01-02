//! `match()` of one row by one field over a lookup file, with the columns that `include`
//! names: the events that a row of the file has in the column, in its letter case or with
//! `ignoreCase=true`, each with those columns.
//!
//! The page: "`include`: Columns to include in the events"; `nrows` is 1 and `strict` true,
//! so the function (also with `nrows=1` written out) "selects only the events that match a key in the file", and "will use the
//! last matching row in the file" (functions-match). The rows of a plan's reference have no
//! places, so where more than one row meets an event the columns are LogScale's to answer
//! (`match_event_counted`). The module takes the columns it holds a row's values in away
//! before the lookup, so that a cell that is missing leaves nothing behind in them. Every
//! other form, a name that the query gives a table of its own, a column of the query's own
//! names, of `@` or of the key, and rows in an order of their own, are left to `join_entry`.

#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::{How, exact, keys_as};
use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Arg;
use opentide_cql::reading::Call;
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::Case as Folding;
use vstd::prelude::*;

use super::super::super::steps::written::{
    each_once, given, names_written, switched, text_written,
};
use super::super::super::{Flow, Lowerer};
use crate::form::{Agg, Aggregate, Frame, From, Keys, Limit, Order, Plan, Predicate, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use super::super::super::all_there;
#[cfg(verus_keep_ghost)]
use super::super::super::asked_row::asked_inputs;
#[cfg(verus_keep_ghost)]
use super::super::super::chooses::{above, filled, holding};
#[cfg(verus_keep_ghost)]
use super::super::super::counted::{counts_rows, lemma_one_counted, numbered_by};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::{lemma_fit_sees, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_count::lemma_counting;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{
    columns_of, lemma_fields_set, of_the_event, sets, sets_in, with_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{
    last_of, lemma_drops, lemma_projects, lemma_sets, lemma_then_holds, says_map,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, Stage, alike, all_alike, arranged, asked, behind, event_of, events, fit, flows,
    in_turn, sits, sound, text_files, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::included::{
    all_one, held, hits, lemma_event_said, lemma_flat_alike, lemma_held, lemma_hits,
    lemma_merged_at, lemma_plain_column, lemma_undotted_column, made_of, of_fields,
};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_all::{
    keys_all, lemma_all_passed, lemma_every_key, lemma_one_key, lemma_rows_met, meets_all, param,
};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::{cell_of, folding, keys_alike, mode_of};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_files;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, column_of, field, source_at};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{Place, lemma_field_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{
    Include, Lookup, Mode, answered, each_makes, enriched, file_row, match_event_counted,
    match_rows, row_answer, row_inputs, taken_column,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{
    names_given, of_parameters, once_each, rows_asked, spelled, switch,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    columns_included, defined_table, file_rows, join_means, looked_up_counted, rows_tried,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, in_any_order};
#[cfg(verus_keep_ghost)]
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched_said::lemma_cell;
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::unmatched::{field_of, kind_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::lookup::lemma_reference;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, is_node, lemma_aggregate_says, lemma_apply_says, lemma_count,
    lemma_filter_says, lemma_frame, lemma_keep_says, lemma_order, lemma_window_says,
    says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    dressed, each, each_pair, lemma_absent, lemma_there, says, says_plan, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::applied::passed_in;
#[cfg(verus_keep_ghost)]
use crate::told::joined::{laid, lemma_apply_runs, lemma_each_gives, run_gives, run_place};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{
    Ground, Names, ground, has_all, has_plans, lemma_node, lemma_table_of, table_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_map_on, set_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{answer, gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::as_map;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table, Tuple, is_order, taken};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, stored, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, one, own, value_at};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::{KeepTies, ListKey, PastKeep};

verus! {

// ----- The names -----
/// The columns the module holds a row's values in.
pub open spec fn helds(k: nat) -> Seq<Text> {
    Seq::new(k, |i: int| held(i))
}

/// A name of a column that `include` may take: none of the module's own, none of `@`.
pub open spec fn plain_name(name: Text) -> bool {
    name.len() > 0 && name[0] != '$' && name[0] != '@'
}

pub open spec fn plain_names(inc: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < inc.len() ==> plain_name(#[trigger] inc[i])
}

/// A field of such a name, or the field's column of any name without `$`, is its own column.
proof fn lemma_column_is(m: Text, c: Text)
    requires
        column_of(m) == c,
        c.len() > 0,
        c[0] != '$',
    ensures
        m == c,
{
    if m.len() > 0 && m[0] == '$' {
        assert(column_of(m)[0] == '$');
    }
}

proof fn lemma_own_column(name: Text)
    requires
        name.len() > 0,
        name[0] != '$',
    ensures
        column_of(name) == name,
        !own(name),
{
}

proof fn lemma_no_field_own(m: Text)
    ensures
        !own(column_of(m)),
{
    if m.len() > 0 && m[0] == '$' {
        assert(column_of(m)[1] == '$');
    }
}

// ----- One row of the input -----
/// A row behind the lookup: its events' columns as they were, the columns of the file's
/// row `f` under the module's names, and the count.
pub open spec fn looked(r0: Record, ra: Record, f: Record, n: nat, inc: Seq<Text>) -> bool {
    &&& value_at(ra, "$matches"@) == Value::Int(n as int)
    &&& forall|i: int|
        0 <= i < inc.len() ==> value_at(ra, #[trigger] held(i)) == value_at(f, inc[i])
    &&& forall|c: Text| !own(c) || of_the_event(c) ==> #[trigger] value_at(ra, c) == value_at(r0, c)
}

/// The value of the column number `i` that `include` names.
pub open spec fn chosen(
    g: Ground,
    query: Text,
    cols: Layout,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    i: int,
    ra: Record,
) -> Value {
    if above(ra, "$matches"@, 1) {
        answer(g.env, "match row"@, asked_inputs(asked(g, query, cols, ra), span, inc[i], fields))
    } else {
        filled(ra, held(i), inc[i])
    }
}

pub open spec fn chosen_all(
    g: Ground,
    query: Text,
    cols: Layout,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    ra: Record,
) -> Seq<Value> {
    Seq::new(inc.len(), |i: int| chosen(g, query, cols, span, fields, inc, i, ra))
}

/// The row behind the columns that are chosen.
pub open spec fn written(ra: Record, new: Record, inc: Seq<Text>, values: Seq<Value>) -> bool {
    forall|c: Text|
        !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == if last_of(inc, c) >= 0 {
            values[last_of(inc, c)]
        } else {
            value_at(ra, c)
        }
}

pub open spec fn fields_to(inc: Seq<Text>) -> Seq<(Text, bool)> {
    inc.map_values(|c: Text| (c, false))
}

/// What is known of a row behind the lookup: that of the flow, of fields that stay.
pub closed spec fn behind_shape(s: Shape, present: Set<Text>, inc: Seq<Text>) -> Shape {
    Shape {
        cols: sets_in(s.cols, fields_to(inc)),
        also: |g: Ground, row: Record| all_there(present.difference(inc.to_set()), row),
        ..s
    }
}

proof fn lemma_last_in(names: Seq<Text>, c: Text)
    ensures
        -1 <= last_of(names, c) < names.len(),
        last_of(names, c) >= 0 ==> names[last_of(names, c)] == c,
        last_of(names, c) < 0 ==> !names.contains(c),
    decreases names.len(),
{
    if names.len() > 0 && names.last() != c {
        let less = names.drop_last();
        lemma_last_in(less, c);
        if names.contains(c) {
            let k = choose|k: int| 0 <= k < names.len() && names[k] == c;
            assert(less[k] == c);
        }
    }
}

/// What is chosen for each column of one row, and what a field of such a name holds.
#[verifier::spinoff_prover]
proof fn lemma_values(
    how: How,
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    span: ByteSpan,
    refs: Seq<Record>,
    j: int,
    n: nat,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    r0: Record,
    ra: Record,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        s.cols.lists =~= Set::empty(),
        plain_names(inc),
        keyed(fields, columns),
        of_fields(t, how, fields, columns, inc),
        0 <= j < refs.len(),
        all_one(stored(refs[j])),
        looked(r0, ra, stored(refs[j]), n, inc),
    ensures
        ({
            let g = ground(w);
            let e0 = event_of(g, s.query, s.cols, r0);
            let values = chosen_all(g, s.query, s.cols, span, fields, inc, ra);
            &&& forall|i: int|
                0 <= i < inc.len() ==> {
                    let c = #[trigger] inc[i];
                    let v = values[i];
                    &&& one_string(v)
                    &&& one(v) == v
                    &&& n > 1 ==> v == row_answer(g.env, source_at(s.query, span), c, e0, t.fields)
                    &&& n <= 1 ==> v == if !(value_at(stored(refs[j]), c) is Missing) {
                        value_at(stored(refs[j]), c)
                    } else {
                        e0(c)
                    }
                }
            &&& forall|m: Text| #[trigger] plain_name(m) ==> e0(m) == holding(ra, m)
        }),
{
    hide(field);
    let g = ground(w);
    let query = s.query;
    let cols = s.cols;
    let e0 = event_of(g, query, cols, r0);
    lemma_same_fit(w, names, s, present, r0, ra);
    assert(sound(g, query, cols, r0));
    let ea = event_of(g, query, cols, ra);
    assert forall|m: Text| m.len() > 0 implies #[trigger] ea(m) == e0(m) by {}
    let qa = asked(g, query, cols, ra);
    let place = Place { query, cols };
    let here = Scope {
        row: ra,
        of: arbitrary(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    lemma_fit_sees(w, names, s, ra, here);
    assert(place.sees(qa, w, here));
    let values = chosen_all(g, query, cols, span, fields, inc, ra);
    let f = stored(refs[j]);
    // A field of a name that `include` takes is its column.
    assert forall|c: Text| #[trigger] plain_name(c) implies field(qa, c) == holding(ra, c) by {
        reveal(field);
        reveal_strlit("@timestamp");
        reveal_strlit("@ingesttimestamp");
        reveal_strlit("@id");
        lemma_own_column(c);
        assert("@timestamp"@[0] == '@' && "@ingesttimestamp"@[0] == '@' && "@id"@[0] == '@');
        assert(qa.cols.elements =~= Map::empty());
        assert(qa.cols.lists =~= Set::empty());
    }
    let same = t.fields.map_values(|m: Text| e0(m));
    assert(t.fields == fields);
    assert(fields.map_values(|m: Text| field(qa, m)) =~= same) by {
        assert forall|i: int| 0 <= i < fields.len() implies field(qa, #[trigger] fields[i]) == e0(
            fields[i],
        ) by {
            assert(fields[i].len() > 0);
            assert(ea(fields[i]) == e0(fields[i]));
        }
    }
    assert forall|i: int| 0 <= i < inc.len() implies {
        let c = #[trigger] inc[i];
        let v = values[i];
        &&& one_string(v)
        &&& one(v) == v
        &&& n > 1 ==> v == row_answer(g.env, source_at(query, span), c, e0, t.fields)
        &&& n <= 1 ==> v == if !(value_at(f, c) is Missing) {
            value_at(f, c)
        } else {
            e0(c)
        }
    } by {
        let c = inc[i];
        assert(plain_name(c));
        assert(above(ra, "$matches"@, 1) == (n > 1)) by {
            reveal_strlit("$matches");
            lemma_undotted_column(ra, "$matches"@);
        }
        if n > 1 {
            let inputs = asked_inputs(qa, span, c, fields);
            assert(inputs == row_inputs(source_at(query, span), c, |m: Text| field(qa, m), fields));
            assert(inputs =~= row_inputs(source_at(query, span), c, e0, t.fields));
        } else {
            lemma_held(i, i);
            lemma_undotted_column(ra, held(i));
            assert(value_at(ra, held(i)) == value_at(f, c));
            assert(one_string(value_at(f, c)));
            assert(holding(ra, held(i)) == one(value_at(f, c)));
            lemma_field_seen(place, qa, w, here, c);
            assert(field(qa, c) == holding(ra, c));
            assert(ea(c) == e0(c));
        }
    }
    assert forall|m: Text| #[trigger] plain_name(m) implies e0(m) == holding(ra, m) by {
        assert(field(qa, m) == holding(ra, m));
        assert(ea(m) == e0(m));
    }
}

/// A row of the input that no row of the file meets, behind the maps: the same event.
#[verifier::spinoff_prover]
proof fn lemma_none_row(
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    r0: Record,
    new: Record,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        plain_names(inc),
        all_there(present, r0),
        written(
            cleared(r0, inc.len()),
            new,
            inc,
            chosen_all(ground(w), s.query, s.cols, span, fields, inc, cleared(r0, inc.len())),
        ),
    ensures
        fit(ground(w), behind_shape(s, present, inc), new),
        alike(
            event_of(ground(w), s.query, sets_in(s.cols, fields_to(inc)), new),
            event_of(ground(w), s.query, s.cols, r0),
        ),
{
    let g = ground(w);
    let query = s.query;
    let cols = s.cols;
    let k = inc.len();
    let ra = cleared(r0, k);
    let e0 = event_of(g, query, cols, r0);
    assert(sound(g, query, cols, r0));
    let values = chosen_all(g, query, cols, span, fields, inc, ra);
    lemma_cleared_values(w, names, s, present, span, fields, inc, r0);
    let to = fields_to(inc);
    assert(columns_of(to) =~= inc) by {
        assert forall|i: int| 0 <= i < inc.len() implies column_of(#[trigger] inc[i]) == inc[i] by {
            assert(plain_name(inc[i]));
            lemma_own_column(inc[i]);
        }
    }
    assert(sets(r0, new, to, values)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(to), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(r0, c)
            }
        } by {
            lemma_cleared_holds(r0, k, c);
        }
    }
    assert forall|i: int| 0 <= i < to.len() implies super::super::super::flow::columns::can_set(
        cols,
        (#[trigger] to[i]).0,
    ) && super::super::super::flow::columns::settled(values[i]) && one_string(values[i]) && (to[i].1
        ==> super::super::super::held::numeral(values[i]) || values[i] is Missing) by {
        assert(plain_name(inc[i]));
        assert(to[i] == (inc[i], false));
        assert(one_string(values[i]) && one(values[i]) == values[i]);
    }
    lemma_fields_set(g, query, cols, r0, new, to, values);
    let after = sets_in(cols, to);
    let is = event_of(g, query, after, new);
    assert forall|m: Text| m.len() > 0 implies #[trigger] is(m) == e0(m) by {
        let i = last_of(columns_of(to), column_of(m));
        lemma_last_in(inc, column_of(m));
        assert(is(m) == with_all(e0, to, values)(m));
        if i >= 0 {
            let c = inc[i];
            assert(plain_name(c));
            lemma_column_is(m, c);
        }
    }
    assert(all_there(present.difference(inc.to_set()), new)) by {
        assert forall|m: Text| #[trigger] present.difference(inc.to_set()).contains(m) implies !(
        value_at(new, column_of(m)) is Missing) by {
            let c = column_of(m);
            lemma_no_field_own(m);
            lemma_last_in(inc, c);
            if last_of(inc, c) >= 0 {
                let i = last_of(inc, c);
                assert(plain_name(inc[i]));
                lemma_column_is(m, c);
                assert(inc.to_set().contains(m));
            }
            assert(value_at(new, c) == value_at(ra, c));
            assert(value_at(ra, c) == value_at(r0, c)) by {
                lemma_cleared_holds(r0, k, c);
            }
        }
    }
}

/// With nothing held, the value chosen for a column is the event's own.
#[verifier::spinoff_prover]
proof fn lemma_cleared_values(
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    r0: Record,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        plain_names(inc),
    ensures
        ({
            let g = ground(w);
            let values = chosen_all(g, s.query, s.cols, span, fields, inc, cleared(r0, inc.len()));
            forall|i: int|
                0 <= i < inc.len() ==> {
                    &&& (#[trigger] values[i]) == event_of(g, s.query, s.cols, r0)(inc[i])
                    &&& one_string(values[i])
                    &&& one(values[i]) == values[i]
                }
        }),
{
    hide(field);
    let g = ground(w);
    let query = s.query;
    let cols = s.cols;
    let k = inc.len();
    let ra = cleared(r0, k);
    lemma_cleared_count(r0, k);
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(ra, c)
        == value_at(r0, c) by {
        lemma_cleared_holds(r0, k, c);
    }
    lemma_same_fit(w, names, s, present, r0, ra);
    let e0 = event_of(g, query, cols, r0);
    let ea = event_of(g, query, cols, ra);
    assert forall|m: Text| m.len() > 0 implies #[trigger] ea(m) == e0(m) by {}
    let qa = asked(g, query, cols, ra);
    let place = Place { query, cols };
    let here = Scope {
        row: ra,
        of: arbitrary(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    lemma_fit_sees(w, names, s, ra, here);
    assert(place.sees(qa, w, here));
    let values = chosen_all(g, query, cols, span, fields, inc, ra);
    assert forall|i: int| 0 <= i < inc.len() implies {
        &&& (#[trigger] values[i]) == e0(inc[i])
        &&& one_string(values[i])
        &&& one(values[i]) == values[i]
    } by {
        let c = inc[i];
        assert(plain_name(c));
        assert(holding(ra, held(i)) is Missing) by {
            let gone = seq!["$matches"@] + helds(k);
            let no = Seq::<(Text, means::Term)>::empty();
            lemma_held(i, i);
            lemma_then_holds(r0, no, Seq::empty(), Seq::empty(), None, gone, held(i));
            assert(gone[i + 1] == held(i));
            lemma_undotted_column(ra, held(i));
        }
        assert(field(qa, c) == holding(ra, c)) by {
            reveal(field);
            reveal_strlit("@timestamp");
            reveal_strlit("@ingesttimestamp");
            reveal_strlit("@id");
            lemma_own_column(c);
            assert("@timestamp"@[0] == '@' && "@ingesttimestamp"@[0] == '@' && "@id"@[0] == '@');
            assert(qa.cols.elements =~= Map::empty());
            assert(qa.cols.lists =~= Set::empty());
        }
        assert(ea(c) == e0(c));
        lemma_field_of_row(w, names, s, r0, c);
    }
}

/// What one row of the input gives: a row of the flow behind the lookup, whose event is the
/// one with the columns of the file's row, or with LogScale's answers.
#[verifier::spinoff_prover]
proof fn lemma_one_row(
    how: How,
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    span: ByteSpan,
    refs: Seq<Record>,
    j: int,
    n: nat,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    r0: Record,
    ra: Record,
    new: Record,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        all_there(present, r0),
        plain_names(inc),
        keyed(fields, columns),
        of_fields(t, how, fields, columns, inc),
        0 <= j < refs.len(),
        all_one(stored(refs[j])),
        looked(r0, ra, stored(refs[j]), n, inc),
        written(ra, new, inc, chosen_all(ground(w), s.query, s.cols, span, fields, inc, ra)),
    ensures
        fit(ground(w), behind_shape(s, present, inc), new),
        ({
            let g = ground(w);
            let e = event_of(g, s.query, s.cols, r0);
            let asked_of = |c: Text| row_answer(g.env, source_at(s.query, span), c, e, t.fields);
            alike(
                event_of(g, s.query, sets_in(s.cols, fields_to(inc)), new),
                if n > 1 {
                    answered(e, t, asked_of)
                } else {
                    enriched(e, file_row(refs[j]), t)
                },
            )
        }),
{
    let g = ground(w);
    let query = s.query;
    let cols = s.cols;
    let e0 = event_of(g, query, cols, r0);
    assert(sound(g, query, cols, r0));
    let values = chosen_all(g, query, cols, span, fields, inc, ra);
    let f = stored(refs[j]);
    lemma_values(how, w, names, s, present, span, refs, j, n, t, fields, columns, inc, r0, ra);
    let to = fields_to(inc);
    assert(columns_of(to) =~= inc) by {
        assert forall|i: int| 0 <= i < inc.len() implies column_of(#[trigger] inc[i]) == inc[i] by {
            assert(plain_name(inc[i]));
            lemma_own_column(inc[i]);
        }
    }
    assert(sets(r0, new, to, values)) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c) == {
            let i = last_of(columns_of(to), c);
            if i >= 0 {
                values[i]
            } else {
                value_at(r0, c)
            }
        } by {
            assert(value_at(ra, c) == value_at(r0, c));
        }
    }
    assert forall|i: int| 0 <= i < to.len() implies super::super::super::flow::columns::can_set(
        cols,
        (#[trigger] to[i]).0,
    ) && super::super::super::flow::columns::settled(values[i]) && one_string(values[i]) && (to[i].1
        ==> super::super::super::held::numeral(values[i]) || values[i] is Missing) by {
        assert(plain_name(inc[i]));
        assert(to[i] == (inc[i], false));
        assert(one_string(values[i]) && one(values[i]) == values[i]);
    }
    lemma_fields_set(g, query, cols, r0, new, to, values);
    let after = sets_in(cols, to);
    let is = event_of(g, query, after, new);
    let asked_of = |c: Text| row_answer(g.env, source_at(query, span), c, e0, t.fields);
    let want = if n > 1 {
        answered(e0, t, asked_of)
    } else {
        enriched(e0, file_row(refs[j]), t)
    };
    assert forall|m: Text| m.len() > 0 implies #[trigger] is(m) == want(m) by {
        let i = last_of(columns_of(to), column_of(m));
        lemma_last_in(inc, column_of(m));
        assert(is(m) == with_all(e0, to, values)(m));
        if i >= 0 {
            let c = inc[i];
            assert(plain_name(c));
            lemma_column_is(m, c);
            assert(taken_column(t, m));
            if n <= 1 {
                assert(plain_name(m));
                lemma_cell(refs[j], c);
                assert(file_row(refs[j])(m) == value_at(f, c));
                assert(one_string(value_at(f, c)));
            }
        } else {
            assert(!taken_column(t, m)) by {
                if inc.contains(m) {
                    let k = choose|k: int| 0 <= k < inc.len() && inc[k] == m;
                    assert(plain_name(inc[k]));
                    lemma_own_column(m);
                }
            }
        }
    }
    let shape = behind_shape(s, present, inc);
    assert(all_there(present.difference(inc.to_set()), new)) by {
        assert forall|m: Text| #[trigger] present.difference(inc.to_set()).contains(m) implies !(
        value_at(new, column_of(m)) is Missing) by {
            let c = column_of(m);
            lemma_no_field_own(m);
            lemma_last_in(inc, c);
            if last_of(inc, c) >= 0 {
                let k = last_of(inc, c);
                assert(plain_name(inc[k]));
                lemma_column_is(m, c);
                assert(inc.to_set().contains(m));
            }
            assert(value_at(new, c) == value_at(ra, c));
        }
    }
}

// ----- The nodes -----
/// The node that takes one of the file's rows that the key meets, with its columns and
/// the count.
pub open spec fn takes_one(
    w: World,
    p: means::Plan,
    cond: Predicate,
    file: Text,
    inc: Seq<Text>,
) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && {
        &&& keep matches Some(names) && names.names.len() == 0 && names.like.len() == 0
        &&& drop.names.len() == 0 && drop.like.len() == 0
        &&& set.len() == inc.len() + 1
        &&& forall|i: int|
            0 <= i < inc.len() ==> #[trigger] set[i] == (held(i), means::Term::Field(inc[i], None))
        &&& set[inc.len() as int] == ("$matches"@, means::Term::Field("$matches"@, None))
        &&& *input matches means::Plan::Keep { input: counted, n, per, order, ties, past } && {
            &&& per.terms.len() == 0
            &&& order matches means::Choice::Set(of) && of.len() == 0
            &&& ties == means::Choice::Set(KeepTies::Pick)
            &&& past == means::Choice::Set(PastKeep::Cut)
            &&& taken(w.env, n) == 1
            &&& *counted matches means::Plan::Window {
                input: met,
                partition,
                order: by,
                frame,
                before,
                after,
                aggs,
            } && {
                &&& partition.terms.len() == 0
                &&& partition.missing is None
                &&& partition.list == means::Choice::Set(ListKey::Whole)
                &&& by matches means::Choice::Set(of) && of.len() == 0
                &&& frame is All
                &&& before is None && after is None
                &&& aggs.len() == 1 && counts_rows(aggs[0], "$matches"@)
                &&& *met matches means::Plan::Filter { input: rows, condition } && {
                    &&& says(cond.formal(), condition)
                    &&& *rows matches means::Plan::Reference { name, .. } && name == file
                }
            }
        }
    }
}

/// The nodes of the step.
pub open spec fn looks(
    w: World,
    p: means::Plan,
    input: formal::Json,
    cond: Predicate,
    file: Text,
    keys: Seq<Term>,
    inc: Seq<Text>,
    set: Seq<(String, Term)>,
    strict: bool,
) -> bool {
    p matches means::Plan::Map { input: q, set: none, keep: k1, drop: d1 } && {
        &&& none.len() == 0 && k1 is None && d1.like.len() == 0
        &&& d1.names == seq!["$matches"@] + helds(inc.len())
        &&& *q matches means::Plan::Map { input: a, set: said, keep: k2, drop: d2 } && {
            &&& k2 is None && d2.names.len() == 0 && d2.like.len() == 0
            &&& said.len() == inc.len() && set.len() == inc.len()
            &&& forall|i: int|
                0 <= i < inc.len() ==> (#[trigger] said[i]).0 == inc[i] && says_term(
                    set[i].1.formal(),
                    said[i].1,
                )
            &&& *a matches means::Plan::Apply { input: b, params, plan, left, max, .. } && {
                &&& left == !strict
                &&& max is None
                &&& params_of(params, keys)
                &&& takes_one(w, *plan, cond, file, inc)
                &&& *b matches means::Plan::Map { input: x, set: nothing, keep: k3, drop: d3 } && {
                    &&& nothing.len() == 0 && k3 is None && d3.like.len() == 0
                    &&& d3.names == seq!["$matches"@] + helds(inc.len())
                    &&& says_plan(input, *x)
                }
            }
        }
    }
}

// ----- What the rows of the input give -----
/// The rows without the columns the module holds values in.
/// A lookup has one column for each field, and each has a name.
pub open spec fn keyed(fields: Seq<Text>, columns: Seq<Text>) -> bool {
    &&& fields.len() == columns.len() > 0
    &&& forall|i: int| 0 <= i < fields.len() ==> (#[trigger] fields[i]).len() > 0
    &&& forall|i: int| 0 <= i < columns.len() ==> (#[trigger] columns[i]).len() > 0
}

/// What each field holds on a row.
pub open spec fn keys_in(
    g: Ground,
    query: Text,
    cols: Layout,
    fields: Seq<Text>,
    row: Record,
) -> Seq<Value> {
    Seq::new(fields.len(), |i: int| field(asked(g, query, cols, row), fields[i]))
}

/// Each term of a key is its field.
pub open spec fn all_worth(
    names: Names,
    query: Text,
    cols: Layout,
    keys: Seq<Term>,
    fields: Seq<Text>,
) -> bool {
    &&& keys.len() == fields.len()
    &&& forall|i: int|
        0 <= i < keys.len() ==> worth_there(
            names,
            query,
            cols,
            #[trigger] keys[i],
            field_of(fields[i]),
        )
}

/// What an `apply` passes in: each term under the parameter of its number.
pub open spec fn params_of(params: Seq<(Text, means::Term)>, keys: Seq<Term>) -> bool {
    &&& params.len() == keys.len()
    &&& forall|i: int|
        0 <= i < keys.len() ==> (#[trigger] params[i]).0 == param(i) && says_term(
            keys[i].formal(),
            params[i].1,
        )
}

pub open spec fn counted_or_not(row: Record) -> bool {
    holding(row, "$matches"@) is Int || holding(row, "$matches"@) is Missing
}

pub open spec fn cleared(r: Record, k: nat) -> Record {
    set_on(
        r,
        Seq::empty(),
        None,
        means::Naming { names: seq!["$matches"@] + helds(k), like: Seq::empty() },
        Seq::empty(),
    )
}

/// What one run of the apply's plan holds, for a row without those columns.
proof fn lemma_run(
    how: How,
    w: World,
    p: means::Plan,
    at: Scope,
    cond: Predicate,
    file: Text,
    columns: Seq<Text>,
    vs: Seq<Value>,
    inc: Seq<Text>,
    r0: Record,
    one_: Tuple,
    optional: bool,
)
    requires
        how.mode is Exact,
        takes_one(w, p, cond, file, inc),
        keys_all(how, cond, columns),
        vs.len() == columns.len(),
        forall|k: int|
            0 <= k < columns.len() ==> at.params.contains_pair(param(k), #[trigger] vs[k])
                && one_string(vs[k]),
        forall|j: int, k: int|
            0 <= j < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[j], #[trigger] columns[k]),
            ),
        forall|j: int|
            0 <= j < (w.env.references)(file).len() ==> all_one(
                #[trigger] stored((w.env.references)(file)[j]),
            ),
        plain_names(inc),
        one_.row == cleared(r0, inc.len()),
    ensures
        ({
            let refs = (w.env.references)(file);
            let at_ = hits(folding(how, w.env), refs, columns, vs);
            table(w, p, at) matches Ok(found) && {
                &&& at_.len() == 0 ==> laid(one_, found, optional) == if optional {
                    seq![one_]
                } else {
                    Seq::<Tuple>::empty()
                }
                &&& at_.len() > 0 ==> exists|k: int, new: Record|
                    {
                        &&& 0 <= k < at_.len()
                        &&& laid(one_, found, optional) == seq![
                            Tuple { row: new, behind: one_.behind },
                        ]
                        &&& #[trigger] looked(r0, new, stored(refs[at_[k]]), at_.len(), inc)
                    }
            }
        }),
{
    let refs = (w.env.references)(file);
    let all = rows_of(w, file);
    assert(all =~= refs.map_values(|r: Record| stored(r)));
    let keep = *p->Map_input;
    let window = *keep->Keep_input;
    let filtered = *window->Window_input;
    let set = p->Map_set;
    let holds = |row: Record| meets_all(Mode::Exact, folding(how, w.env), vs, columns, row);
    lemma_rows_met(how, w, filtered, at.part(0).part(0).part(0), cond, columns, file, vs);
    let from = inc.push("$matches"@);
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).1 == means::Term::Field(
        from[i],
        None,
    ) by {
        if i < inc.len() {
            assert(set[i] == (held(i), means::Term::Field(inc[i], None)));
        }
    }
    lemma_one_counted(w, p, at, "$matches"@, from);
    let rows = crate::told::kept(unbacked(all), holds);
    let at_ = hits(folding(how, w.env), refs, columns, vs);
    lemma_hits(folding(how, w.env), refs, columns, vs);
    // The rows kept are those of the numbers that are met.
    let numbers = Seq::new(refs.len(), |j: int| j);
    let meets_at = |j: int|
        meets_all(Mode::Exact, folding(how, w.env), vs, columns, stored(refs[j]));
    let of = unbacked(all);
    assert(at_ == numbers.filter(meets_at));
    super::super::super::flow::orders::lemma_filter_made(
        numbers,
        |j: int| of[j],
        |one: Tuple| holds(one.row),
        meets_at,
    );
    assert(numbers.map_values(|j: int| of[j]) =~= of);
    assert(rows == at_.map_values(|j: int| of[j]));
    let found = table(w, p, at)->Ok_0;
    if at_.len() == 0 {
        assert(found.len() == 0);
        assert(laid(one_, found, optional) =~= if optional {
            seq![one_]
        } else {
            Seq::<Tuple>::empty()
        });
    } else {
        let k = choose|k: int|
            0 <= k < rows.len() && found[0] == (Tuple {
                row: super::super::super::counted::copied(
                    numbered_by((#[trigger] rows[k]).row, "$matches"@, rows.len()),
                    set,
                    from,
                ),
                behind: rows[k].behind,
            });
        let j = at_[k];
        assert(rows[k] == of[j]);
        let f = stored(refs[j]);
        assert(rows[k].row == f);
        let numbered = numbered_by(f, "$matches"@, at_.len());
        let cells = super::super::super::counted::copied(numbered, set, from);
        let new = merged(one_.row, cells);
        let beside = Tuple { row: new, behind: one_.behind };
        assert(one_.behind.union(found[0].behind) =~= one_.behind);
        assert(laid(one_, found, optional) =~= seq![beside]);
        lemma_taken(r0, f, at_.len(), inc, set, from);
        assert(looked(r0, new, f, at_.len(), inc));
    }
}

/// The columns of the row that is taken, laid over the input's.
#[verifier::spinoff_prover]
proof fn lemma_taken(
    r0: Record,
    f: Record,
    n: nat,
    inc: Seq<Text>,
    set: Seq<(Text, means::Term)>,
    from: Seq<Text>,
)
    requires
        plain_names(inc),
        all_one(f),
        from == inc.push("$matches"@),
        set.len() == inc.len() + 1,
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] set[i]).0 == held(i),
        set[inc.len() as int].0 == "$matches"@,
    ensures
        looked(
            r0,
            merged(
                cleared(r0, inc.len()),
                super::super::super::counted::copied(numbered_by(f, "$matches"@, n), set, from),
            ),
            f,
            n,
            inc,
        ),
{
    let numbered = numbered_by(f, "$matches"@, n);
    let cells = super::super::super::counted::copied(numbered, set, from);
    let names = Seq::new(set.len(), |i: int| set[i].0);
    let values = Seq::new(set.len(), |i: int| one(column(Value::Map(numbered), from[i])));
    let nothing = Some(Seq::<Text>::empty());
    let empty = Seq::<(Text, Value)>::empty();
    let none = means::Naming { names: Seq::empty(), like: Seq::empty() };
    assert forall|c: Text| #[trigger]
        value_at(cells, c) == if last_of(names, c) >= 0 {
            values[last_of(names, c)]
        } else {
            Value::Missing
        } by {
        lemma_then_holds(empty, set, names, values, nothing, Seq::empty(), c);
        let stay = Some(none);
        assert(set_on(empty, set, stay, none, values) == cells) by {
            let left = opentide_semantics::nodes::staying(empty, stay, none);
            broadcast use vstd::seq_lib::group_filter_ensures;

            if left.len() > 0 {
                assert(left.contains(left[0]));
            }
            assert(left =~= empty);
            assert(Seq::new(set.len(), |k: int| (set[k].0, values[k])) =~= Seq::new(
                set.len(),
                |j: int| (set[j].0, one(column(Value::Map(numbered), from[j]))),
            ));
        }
        assert(empty.len() == 0);
    }
    let r1 = cleared(r0, inc.len());
    let go = means::Naming { names: (seq!["$matches"@] + helds(inc.len())), like: Seq::empty() };
    assert forall|c: Text| #[trigger]
        value_at(r1, c) == if (seq!["$matches"@] + helds(inc.len())).contains(c) {
            Value::Missing
        } else {
            value_at(r0, c)
        } by {
        let no = Seq::<(Text, means::Term)>::empty();
        lemma_then_holds(
            r0,
            no,
            Seq::empty(),
            Seq::empty(),
            None,
            (seq!["$matches"@] + helds(inc.len())),
            c,
        );
    }
    let ra = merged(r1, cells);
    assert forall|c: Text| value_at(ra, c) == #[trigger] value_at(ra, c) implies value_at(ra, c)
        == if value_at(cells, c) is Missing {
        value_at(r1, c)
    } else {
        value_at(cells, c)
    } by {
        lemma_merged_at(r1, cells, c);
    }
    // The count.
    let k = inc.len() as int;
    reveal_strlit("$matches");
    assert(names[k] == "$matches"@);
    assert(last_of(names, "$matches"@) == k) by {
        assert(names.last() == "$matches"@);
    }
    assert(value_at(numbered, "$matches"@) == Value::Int(n as int)) by {
        opentide_semantics::kept_columns::lemma_over(
            f,
            seq![("$matches"@, Value::Int(n as int))],
            "$matches"@,
        );
        reveal_with_fuel(opentide_semantics::value::place, 2);
    }
    lemma_undotted_column(numbered, "$matches"@);
    assert(values[k] == Value::Int(n as int));
    lemma_merged_at(r1, cells, "$matches"@);
    // Each column that is held.
    assert forall|i: int| 0 <= i < inc.len() implies value_at(ra, #[trigger] held(i)) == value_at(
        f,
        inc[i],
    ) by {
        let c = held(i);
        assert((seq!["$matches"@] + helds(inc.len()))[i + 1] == c);
        assert((seq!["$matches"@] + helds(inc.len())).contains(c));
        lemma_held(i, i);
        lemma_last_in(names, c);
        assert(names[i] == c);
        assert(names.contains(c));
        let at = last_of(names, c);
        assert(at == i) by {
            if at == k {
                assert(names[at] == "$matches"@);
            } else {
                lemma_held(at, i);
                assert(names[at] == held(at));
            }
        }
        let column_ = inc[i];
        assert(plain_name(column_));
        assert forall|m: Text| m != "$matches"@ implies #[trigger] value_at(numbered, m)
            == value_at(f, m) by {
            opentide_semantics::kept_columns::lemma_over(
                f,
                seq![("$matches"@, Value::Int(n as int))],
                m,
            );
            reveal_with_fuel(opentide_semantics::value::place, 2);
        }
        assert forall|m: Text| one_string(#[trigger] value_at(numbered, m)) by {
            if m != "$matches"@ {
                assert(one_string(value_at(f, m)));
            }
        }
        lemma_plain_column(numbered, column_);
        assert(values[i] == one(value_at(f, column_)));
        assert(one_string(value_at(f, column_)));
        assert(helds(inc.len())[i] == c);
        assert(helds(inc.len()).contains(c));
        lemma_merged_at(r1, cells, c);
    }
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(ra, c)
        == value_at(r0, c) by {
        reveal_strlit("$matches");
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("$id");
        assert(c != "$matches"@) by {
            assert("$matches"@[1] == 'm' && "$matches"@.len() == 8);
            assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3);
            assert("$arrived"@[1] == 'a');
        }
        assert forall|i: int| 0 <= i < inc.len() implies #[trigger] held(i) != c by {
            lemma_held(i, i);
        }
        lemma_last_in(names, c);
        assert(!helds(inc.len()).contains(c));
        assert(last_of(names, c) < 0) by {
            let at = last_of(names, c);
            if at >= 0 {
                if at < k {
                    assert(names[at] == held(at));
                }
            }
        }
        lemma_merged_at(r1, cells, c);
    }
}

// ----- The flow -----
/// The stage of the lookup.
pub open spec fn lookup_stage(file: Text, t: Lookup, written_: Text) -> Stage {
    looked_up_counted(file_rows(file), t, written_)
}

/// The lists of events, each those of a table.
proof fn lemma_flat_events(g: Ground, s: Shape, parts: Seq<Table>)
    ensures
        events(g, s, parts.flatten()) == parts.map_values(|p: Table| events(g, s, p)).flatten(),
    decreases parts.len(),
{
    let each = parts.map_values(|p: Table| events(g, s, p));
    if parts.len() == 0 {
        assert(events(g, s, parts.flatten()) =~= each.flatten());
    } else {
        let less = parts.drop_last();
        lemma_flat_events(g, s, less);
        assert(parts =~= less.push(parts.last()));
        less.lemma_flatten_push(parts.last());
        let few = less.map_values(|p: Table| events(g, s, p));
        assert(each =~= few.push(events(g, s, parts.last())));
        few.lemma_flatten_push(events(g, s, parts.last()));
        assert(events(g, s, less.flatten() + parts.last()) =~= events(g, s, less.flatten())
            + events(g, s, parts.last()));
    }
}

/// What the apply gives for one row of the input: nothing where no row of the file meets
/// its key, and else one row with the columns of one that does.
pub open spec fn taken_row(
    case: Folding,
    refs: Seq<Record>,
    columns: Seq<Text>,
    vs: Seq<Value>,
    inc: Seq<Text>,
    one_: Tuple,
    part: Table,
    left: bool,
) -> bool {
    let at_ = hits(case, refs, columns, vs);
    &&& at_.len() == 0 ==> part == if left {
        seq![Tuple { row: cleared(one_.row, inc.len()), behind: one_.behind }]
    } else {
        Seq::<Tuple>::empty()
    }
    &&& at_.len() > 0 ==> exists|h: int, new: Record|
        {
            &&& 0 <= h < at_.len()
            &&& part == seq![Tuple { row: new, behind: one_.behind }]
            &&& #[trigger] looked(one_.row, new, stored(refs[at_[h]]), at_.len(), inc)
        }
}

/// What the apply gives, over the input's rows without the columns that hold values.
#[verifier::spinoff_prover]
proof fn lemma_applied(
    how: How,
    w: World,
    applied: means::Plan,
    at: Scope,
    names: Names,
    s: Shape,
    present: Set<Text>,
    cond: Predicate,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    keys: Seq<Term>,
    rows: Table,
    strict: bool,
)
    requires
        how.mode is Exact,
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        applied matches means::Plan::Apply { input: b, params, plan, left, max, .. } && {
            &&& left == !strict
            &&& max is None
            &&& params_of(params, keys)
            &&& takes_one(w, *plan, cond, file, inc)
            &&& table(w, *b, at.part(0)) == Ok::<Table, Stop>(
                rows.map_values(|t: Tuple| Tuple { row: cleared(t.row, inc.len()), ..t }),
            )
        },
        forall|i: int| 0 <= i < rows.len() ==> fit(ground(w), s, (#[trigger] rows[i]).row),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        keys_all(how, cond, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|j: int, k: int|
            0 <= j < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[j], #[trigger] columns[k]),
            ),
        forall|j: int|
            0 <= j < (w.env.references)(file).len() ==> all_one(
                #[trigger] stored((w.env.references)(file)[j]),
            ),
        plain_names(inc),
        keyed(fields, columns),
    ensures
        exists|parts: Seq<Table>|
            {
                &&& #[trigger] parts.len() == rows.len()
                &&& table(w, applied, at) == Ok::<Table, Stop>(parts.flatten())
                &&& forall|i: int|
                    0 <= i < rows.len() ==> taken_row(
                        folding(how, w.env),
                        (w.env.references)(file),
                        columns,
                        keys_in(ground(w), s.query, s.cols, fields, (#[trigger] rows[i]).row),
                        inc,
                        rows[i],
                        parts[i],
                        !strict,
                    )
            },
{
    let g = ground(w);
    let k = inc.len();
    let params = applied->Apply_params;
    let plan = *applied->Apply_plan;
    let refs = (w.env.references)(file);
    let cleared_rows = rows.map_values(|t: Tuple| Tuple { row: cleared(t.row, k), ..t });
    let key_of = |row: Record| keys_in(g, s.query, s.cols, fields, row);
    let values = |row: Record| key_of(row);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] fit(g, s, cleared_rows[i].row)
        && key_of(cleared_rows[i].row) == key_of(rows[i].row) && (forall|x: int|
        0 <= x < fields.len() ==> one_string(#[trigger] key_of(rows[i].row)[x])) by {
        let r0 = rows[i].row;
        assert(fit(g, s, r0));
        lemma_cleared(w, names, s, present, r0, k, fields[0]);
        assert forall|x: int| 0 <= x < fields.len() implies #[trigger] key_of(
            cleared_rows[i].row,
        )[x] == key_of(r0)[x] && one_string(key_of(r0)[x]) by {
            assert(fields[x].len() > 0);
            lemma_cleared(w, names, s, present, r0, k, fields[x]);
        }
        assert(key_of(cleared_rows[i].row) =~= key_of(r0));
    }
    let good = |row: Record| fit(g, s, row);
    assert(params.len() == keys.len());
    assert forall|here: Scope, i: int|
        within(here, at) && good(here.row) && 0 <= i < params.len() implies #[trigger] gives(
        w,
        params[i].1,
        here,
        values(here.row)[i],
    ) by {
        assert(sound(g, s.query, s.cols, here.row));
        assert(worth_there(names, s.query, s.cols, keys[i], field_of(fields[i])));
        let says = field_of(fields[i]);
        assert(worth(w, keys[i], here, says(asked(g, s.query, s.cols, here.row))));
        assert(says_term(keys[i].formal(), params[i].1));
    }
    assert forall|i: int| 0 <= i < cleared_rows.len() implies good(
        #[trigger] cleared_rows[i].row,
    ) by {
        assert(fit(g, s, cleared_rows[i].row));
    }
    lemma_apply_runs(w, applied, at, values, good);
    let gone = |i: int|
        run_gives(
            w,
            plan,
            at,
            i,
            cleared_rows[i],
            passed_in(params, values(cleared_rows[i].row)),
            !strict,
        );
    let parts = Seq::new(rows.len(), |i: int| gone(i)->Ok_0);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] gone(i) == Ok::<Table, Stop>(
        parts[i],
    ) && taken_row(
        folding(how, w.env),
        refs,
        columns,
        key_of(rows[i].row),
        inc,
        rows[i],
        parts[i],
        !strict,
    ) by {
        let r0 = rows[i].row;
        assert(fit(g, s, cleared_rows[i].row));
        let given = passed_in(params, values(cleared_rows[i].row));
        let vs = key_of(r0);
        assert(params.len() == vs.len());
        assert forall|x: int| 0 <= x < params.len() implies (#[trigger] params[x]).0 == param(
            x,
        ) by {
            assert(says_term(keys[x].formal(), params[x].1));
        }
        lemma_all_passed(params, vs);
        let here = run_place(at, i, cleared_rows[i].row, given);
        assert forall|x: int| 0 <= x < columns.len() implies here.params.contains_pair(
            param(x),
            #[trigger] vs[x],
        ) && one_string(vs[x]) by {
            assert(as_map(given).contains_pair(param(x), vs[x]));
        }
        lemma_run(
            how,
            w,
            plan,
            here,
            cond,
            file,
            columns,
            key_of(r0),
            inc,
            r0,
            cleared_rows[i],
            !strict,
        );
    }
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] gone(i) == Ok::<Table, Stop>(
        parts[i],
    ) by {}
    lemma_each_gives(rows.len(), gone, parts);
    assert(parts.take(rows.len() as int) =~= parts);
    assert(table(w, applied, at) == Ok::<Table, Stop>(parts.flatten()));
    assert forall|i: int| 0 <= i < rows.len() implies taken_row(
        folding(how, w.env),
        refs,
        columns,
        keys_in(g, s.query, s.cols, fields, (#[trigger] rows[i]).row),
        inc,
        rows[i],
        parts[i],
        !strict,
    ) by {
        assert(gone(i) == Ok::<Table, Stop>(parts[i]));
    }
}

/// What the two maps behind the apply make of one of its rows.
pub open spec fn ended(
    g: Ground,
    query: Text,
    cols: Layout,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    said: Seq<(Text, means::Term)>,
    t: Tuple,
) -> Tuple {
    Tuple {
        row: set_on(
            set_on(
                t.row,
                said,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                chosen_all(g, query, cols, span, fields, inc, t.row),
            ),
            Seq::empty(),
            None,
            means::Naming { names: seq!["$matches"@] + helds(inc.len()), like: Seq::empty() },
            Seq::empty(),
        ),
        ..t
    }
}

/// What the two maps behind the apply give.
#[verifier::spinoff_prover]
proof fn lemma_mapped_both(
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    names: Names,
    s: Shape,
    cond: Predicate,
    file: Text,
    fields: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    keys: Seq<Term>,
    set: Seq<(String, Term)>,
    found: Table,
    strict: bool,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        looks(w, p, input, cond, file, keys, inc, set, strict),
        table(w, *(*p->Map_input)->Map_input, at.part(0).part(0)) == Ok::<Table, Stop>(found),
        forall|x: int|
            0 <= x < found.len() ==> fit(ground(w), s, (#[trigger] found[x]).row) && counted_or_not(
                found[x].row,
            ),
        forall|q: Asked, w: World, here: Scope, i: int|
            #![trigger (Place { query: s.query, cols: s.cols }).sees(q, w, here), set[i]]
            (Place { query: s.query, cols: s.cols }).sees(q, w, here) && counted_or_not(here.row)
                && 0 <= i < inc.len() ==> worth(
                w,
                set[i].1,
                here,
                if above(here.row, "$matches"@, 1) {
                    answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
                } else {
                    filled(here.row, held(i), inc[i])
                },
            ),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(
            found.map_values(
                |t: Tuple|
                    ended(
                        ground(w),
                        s.query,
                        s.cols,
                        span,
                        fields,
                        inc,
                        (*p->Map_input)->Map_set,
                        t,
                    ),
            ),
        ),
{
    let g = ground(w);
    let k = inc.len();
    let stripped = *p->Map_input;
    let said = stripped->Map_set;
    let nothing = |row: Record| Seq::<Value>::empty();
    let all_rows_ = |row: Record| true;
    let ready = |row: Record| fit(g, s, row) && counted_or_not(row);
    let chosen_ = |row: Record| chosen_all(g, s.query, s.cols, span, fields, inc, row);
    let mid_at = at.part(0);
    assert forall|here: Scope, i: int|
        within(here, mid_at) && ready(here.row) && 0 <= i < said.len() implies #[trigger] gives(
        w,
        said[i].1,
        here,
        chosen_(here.row)[i],
    ) by {
        lemma_fit_sees(w, names, s, here.row, here);
        let q = asked(g, s.query, s.cols, here.row);
        assert((Place { query: s.query, cols: s.cols }).sees(q, w, here));
        assert(said[i].0 == inc[i]);
        let v = if above(here.row, "$matches"@, 1) {
            answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
        } else {
            filled(here.row, held(i), inc[i])
        };
        assert(worth(w, set[i].1, here, v));
        assert(v == chosen_(here.row)[i]);
    }
    assert forall|x: int| 0 <= x < found.len() implies ready((#[trigger] found[x]).row) by {}
    lemma_map_on(w, stripped, mid_at, chosen_, ready);
    let mid = table(w, stripped, mid_at)->Ok_0;
    lemma_map_on(w, p, at, nothing, all_rows_);
    let out = table(w, p, at)->Ok_0;
    let end = |t: Tuple| ended(g, s.query, s.cols, span, fields, inc, said, t);
    assert(out =~= found.map_values(end)) by {
        assert(stripped->Map_drop.names =~= Seq::empty() && stripped->Map_drop.like
            =~= Seq::empty());
        assert(p->Map_set =~= Seq::empty());
        assert(p->Map_drop.like =~= Seq::empty());
        assert(p->Map_drop.names == seq!["$matches"@] + helds(k));
        assert(mid.len() == found.len() && out.len() == mid.len());
    }
}

/// What one row of the input gives: the events that `match()` makes of it.
#[verifier::spinoff_prover]
proof fn lemma_done_row(
    how: How,
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    span: ByteSpan,
    refs: Seq<Record>,
    t: Lookup,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    said: Seq<(Text, means::Term)>,
    one_: Tuple,
    part: Table,
    left: bool,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, one_.row),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        s.cols.lists =~= Set::empty(),
        plain_names(inc),
        keyed(fields, columns),
        of_fields(t, how, fields, columns, inc),
        t.strict == !left,
        forall|j: int| 0 <= j < refs.len() ==> all_one(#[trigger] stored(refs[j])),
        said.len() == inc.len(),
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] said[i]).0 == inc[i],
        taken_row(
            folding(how, w.env),
            refs,
            columns,
            keys_in(ground(w), s.query, s.cols, fields, one_.row),
            inc,
            one_,
            part,
            left,
        ),
    ensures
        ({
            let g = ground(w);
            let e = event_of(g, s.query, s.cols, one_.row);
            let asked_of = |c: Text| row_answer(g.env, source_at(s.query, span), c, e, t.fields);
            let t_shape = behind_shape(s, present, inc);
            let done = part.map_values(
                |x: Tuple| ended(g, s.query, s.cols, span, fields, inc, said, x),
            );
            &&& all_alike(
                made_of(
                    folding(how, w.env),
                    refs,
                    t,
                    columns,
                    keys_in(g, s.query, s.cols, fields, one_.row),
                    e,
                    asked_of,
                ),
                events(g, t_shape, done),
            )
            &&& forall|x: int| 0 <= x < done.len() ==> fit(g, t_shape, (#[trigger] done[x]).row)
        }),
{
    let g = ground(w);
    let r0 = one_.row;
    let vs = keys_in(g, s.query, s.cols, fields, r0);
    let e = event_of(g, s.query, s.cols, r0);
    let asked_of = |c: Text| row_answer(g.env, source_at(s.query, span), c, e, t.fields);
    let t_shape = behind_shape(s, present, inc);
    let end = |x: Tuple| ended(g, s.query, s.cols, span, fields, inc, said, x);
    let done = part.map_values(end);
    let at_ = hits(folding(how, w.env), refs, columns, vs);
    lemma_hits(folding(how, w.env), refs, columns, vs);
    let made = made_of(folding(how, w.env), refs, t, columns, vs, e, asked_of);
    if at_.len() > 0 {
        let (h, ra) = choose|h: int, new: Record|
            {
                &&& 0 <= h < at_.len()
                &&& part == seq![Tuple { row: new, behind: one_.behind }]
                &&& #[trigger] looked(r0, new, stored(refs[at_[h]]), at_.len(), inc)
            };
        let j = at_[h];
        let tuple = part[0];
        let new = end(tuple).row;
        assert(done =~= seq![end(tuple)]);
        let values = chosen_all(g, s.query, s.cols, span, fields, inc, ra);
        lemma_ends(ra, said, inc, values, new);
        assert(all_there(present, r0));
        lemma_one_row(
            how,
            w,
            names,
            s,
            present,
            span,
            refs,
            j,
            at_.len(),
            t,
            fields,
            columns,
            inc,
            r0,
            ra,
            new,
        );
        assert(made.len() == 1);
        if at_.len() == 1 {
            assert(h == 0);
        }
        assert(events(g, t_shape, done)[0] == event_of(g, t_shape.query, t_shape.cols, new));
    } else if left {
        let none = Tuple { row: cleared(r0, inc.len()), behind: one_.behind };
        let tuple = part[0];
        assert(tuple == none);
        let ra = none.row;
        let new = end(tuple).row;
        assert(done =~= seq![end(tuple)]);
        let values = chosen_all(g, s.query, s.cols, span, fields, inc, ra);
        lemma_ends(ra, said, inc, values, new);
        assert(all_there(present, r0));
        lemma_none_row(w, names, s, present, span, fields, inc, r0, new);
        assert(made =~= seq![e]);
        assert(events(g, t_shape, done)[0] == event_of(g, t_shape.query, t_shape.cols, new));
    } else {
        assert(done =~= Seq::<Tuple>::empty());
        assert(made =~= Seq::<Event>::empty());
    }
}

/// The rows that `match()` makes of rows that sit, as rows of the flow behind it.
#[verifier::spinoff_prover]
proof fn lemma_stage_sits(
    how: How,
    g: Ground,
    s: Shape,
    t_shape: Shape,
    may: May,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    rows: Table,
    done: Seq<Table>,
    strict: bool,
)
    requires
        how.mode is Exact,
        sits(g, s, may, rows),
        t_shape.query == s.query,
        t_shape.by == s.by,
        forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b),
        keyed(fields, columns),
        forall|j: int|
            0 <= j < (g.env.references)(file).len() ==> all_one(
                #[trigger] stored((g.env.references)(file)[j]),
            ),
        done.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> all_alike(
                made_of(
                    folding(how, g.env),
                    (g.env.references)(file),
                    taking(how, fields, columns, inc, strict),
                    columns,
                    keys_in(g, s.query, s.cols, fields, (#[trigger] rows[i]).row),
                    event_of(g, s.query, s.cols, rows[i].row),
                    |c: Text|
                        row_answer(
                            g.env,
                            source_at(s.query, span),
                            c,
                            event_of(g, s.query, s.cols, rows[i].row),
                            fields,
                        ),
                ),
                events(g, t_shape, done[i]),
            ),
        forall|i: int, x: int|
            0 <= i < rows.len() && 0 <= x < done[i].len() ==> fit(
                g,
                t_shape,
                (#[trigger] done[i][x]).row,
            ),
    ensures
        sits(
            g,
            t_shape,
            behind(
                may,
                lookup_stage(
                    file,
                    taking(how, fields, columns, inc, strict),
                    source_at(s.query, span),
                ),
            ),
            done.flatten(),
        ),
{
    let t = taking(how, fields, columns, inc, strict);
    let refs = (g.env.references)(file);
    let out = done.flatten();
    let e = |i: int| event_of(g, s.query, s.cols, rows[i].row);
    let asked_of = |i: int|
        |c: Text| row_answer(g.env, source_at(s.query, span), c, e(i), t.fields);
    let made = Seq::new(
        rows.len(),
        |i: int|
            made_of(
                folding(how, g.env),
                refs,
                t,
                columns,
                keys_in(g, s.query, s.cols, fields, rows[i].row),
                e(i),
                asked_of(i),
            ),
    );
    assert forall|x: int| 0 <= x < out.len() implies fit(g, t_shape, (#[trigger] out[x]).row) by {
        lemma_in_parts(done, x);
        let (i, y) = choose|i: int, y: int|
            0 <= i < done.len() && 0 <= y < done[i].len() && out[x] == #[trigger] done[i][y];
        assert(fit(g, t_shape, done[i][y].row));
    }
    let after_may = behind(may, lookup_stage(file, t, source_at(s.query, span)));
    let as_they = Seq::new(out.len(), |i: int| i);
    assert(in_turn(g, t_shape.by, out, as_they));
    let was = Seq::new(rows.len(), |i: int| i);
    assert(in_turn(g, s.by, rows, was));
    let before = arranged(events(g, s, rows), was);
    assert(may(g, before));
    assert(before =~= events(g, s, rows));
    let flat = made.flatten();
    lemma_flat_events(g, t_shape, done);
    let shown = done.map_values(|p: Table| events(g, t_shape, p));
    assert forall|i: int| 0 <= i < made.len() implies all_alike(#[trigger] made[i], shown[i]) by {
        assert(all_alike(
            made_of(
                folding(how, g.env),
                refs,
                t,
                columns,
                keys_in(g, s.query, s.cols, fields, rows[i].row),
                event_of(g, s.query, s.cols, rows[i].row),
                asked_of(i),
            ),
            events(g, t_shape, done[i]),
        ));
    }
    lemma_flat_alike(made, shown);
    assert(all_alike(flat, events(g, t_shape, out)));
    assert forall|order: Seq<int>| #[trigger] in_turn(g, t_shape.by, out, order) implies after_may(
        g,
        arranged(events(g, t_shape, out), order),
    ) by {
        assert(flat.len() == out.len());
        let now = order.map_values(|i: int| flat[i]);
        let stage = lookup_stage(file, t, source_at(s.query, span));
        let file_events = refs.map_values(|r: Record| file_row(r));
        let rows_ = file_rows(file);
        assert(rows_(g, file_events));
        let asked_name = |e: Event|
            |c: Text| row_answer(g.env, source_at(s.query, span), c, e, t.fields);
        let makes = |e: Event, made_: Events|
            match_event_counted(rows_asked(g), file_events, t, e, made_, asked_name(e));
        assert forall|i: int| 0 <= i < before.len() implies makes(
            before[i],
            #[trigger] made[i],
        ) by {
            assert(before[i] == e(i));
            assert(fields.map_values(|f: Text| before[i](f)) =~= keys_in(
                g,
                s.query,
                s.cols,
                fields,
                rows[i].row,
            ));
            assert(asked_name(before[i]) =~= asked_of(i));
            lemma_event_said(
                rows_asked(g),
                how,
                refs,
                t,
                fields,
                columns,
                inc,
                before[i],
                asked_name(before[i]),
            );
        }
        assert(is_order(order, flat.len()));
        assert(in_any_order(flat, now));
        assert(each_makes(before, makes, now));
        assert(stage(g, before, now));
        let shown_ = arranged(events(g, t_shape, out), order);
        assert(all_alike(now, shown_)) by {
            assert forall|i: int| 0 <= i < now.len() implies alike(
                #[trigger] now[i],
                shown_[i],
            ) by {
                assert(0 <= order[i] < flat.len());
                assert(alike(flat[order[i]], events(g, t_shape, out)[order[i]]));
            }
        }
    }
}

/// What the nodes give in a run: the parts that the input's rows give, each mapped.
#[verifier::spinoff_prover]
proof fn lemma_gives_table(
    how: How,
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    present: Set<Text>,
    cond: Predicate,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    keys: Seq<Term>,
    set: Seq<(String, Term)>,
    strict: bool,
)
    requires
        how.mode is Exact,
        flows(input, names, s, may),
        has_plans(w, names),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        looks(w, p, input, cond, file, keys, inc, set, strict),
        s.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        keys_all(how, cond, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|q: Asked, w: World, here: Scope, i: int|
            #![trigger (Place { query: s.query, cols: s.cols }).sees(q, w, here), set[i]]
            (Place { query: s.query, cols: s.cols }).sees(q, w, here) && counted_or_not(here.row)
                && 0 <= i < inc.len() ==> worth(
                w,
                set[i].1,
                here,
                if above(here.row, "$matches"@, 1) {
                    answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
                } else {
                    filled(here.row, held(i), inc[i])
                },
            ),
        plain_names(inc),
        keyed(fields, columns),
    ensures
        ({
            let g = ground(w);
            let stripped = *p->Map_input;
            let said = stripped->Map_set;
            let read = *(*(*stripped->Map_input)->Apply_input)->Map_input;
            let reads = table(w, read, at.part(0).part(0).part(0).part(0));
            &&& reads matches Ok(rows) && sits(g, s, may, rows) && exists|parts: Seq<Table>|
                {
                    &&& #[trigger] parts.len() == rows.len()
                    &&& table(w, p, at) == Ok::<Table, Stop>(
                        done_of(g, s.query, s.cols, span, fields, inc, said, parts).flatten(),
                    )
                    &&& forall|i: int|
                        0 <= i < rows.len() ==> taken_row(
                            folding(how, w.env),
                            (g.env.references)(file),
                            columns,
                            keys_in(g, s.query, s.cols, fields, (#[trigger] rows[i]).row),
                            inc,
                            rows[i],
                            parts[i],
                            !strict,
                        )
                }
        }),
{
    hide(sound);
    let g = ground(w);
    assert((names.given)(g));
    assert(text_files(g));
    let k = inc.len();
    let t = taking(how, fields, columns, inc, strict);
    let stripped = *p->Map_input;
    let applied = *stripped->Map_input;
    let clear = *applied->Apply_input;
    let read = *clear->Map_input;
    let said = stripped->Map_set;
    let place = at.part(0).part(0);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    lemma_table_of(w, input, read, place.part(0).part(0), names, first);
    let rows = table(w, read, place.part(0).part(0))->Ok_0;
    assert(sits(g, s, may, rows));
    // Without the columns that hold a row's values.
    let clear_at = place.part(0);
    let nothing = |row: Record| Seq::<Value>::empty();
    let all_rows_ = |row: Record| true;
    lemma_map_on(w, clear, clear_at, nothing, all_rows_);
    let cleared_rows = table(w, clear, clear_at)->Ok_0;
    assert(cleared_rows =~= rows.map_values(|t: Tuple| Tuple { row: cleared(t.row, k), ..t })) by {
        assert(clear->Map_set =~= Seq::empty());
        assert(clear->Map_drop.like =~= Seq::empty());
        assert(clear->Map_drop.names == seq!["$matches"@] + helds(k));
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] cleared_rows[i] == (Tuple {
            row: cleared(rows[i].row, k),
            ..rows[i]
        }) by {}
    }
    let refs = (g.env.references)(file);
    lemma_text_cells(g, w, file, columns);
    assert(refs == (w.env.references)(file));
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, s, (#[trigger] rows[i]).row) by {}
    lemma_applied(
        how,
        w,
        applied,
        place,
        names,
        s,
        present,
        cond,
        file,
        fields,
        columns,
        inc,
        keys,
        rows,
        strict,
    );
    let parts = choose|parts: Seq<Table>|
        {
            &&& #[trigger] parts.len() == rows.len()
            &&& table(w, applied, place) == Ok::<Table, Stop>(parts.flatten())
            &&& forall|i: int|
                0 <= i < rows.len() ==> taken_row(
                    folding(how, w.env),
                    (w.env.references)(file),
                    columns,
                    keys_in(ground(w), s.query, s.cols, fields, (#[trigger] rows[i]).row),
                    inc,
                    rows[i],
                    parts[i],
                    !strict,
                )
        };
    let found = parts.flatten();
    assert forall|x: int| 0 <= x < found.len() implies fit(g, s, (#[trigger] found[x]).row)
        && counted_or_not(found[x].row) by {
        lemma_in_parts(parts, x);
        let (i, y) = choose|i: int, y: int|
            0 <= i < parts.len() && 0 <= y < parts[i].len() && found[x] == #[trigger] parts[i][y];
        let r0 = rows[i].row;
        let v = keys_in(g, s.query, s.cols, fields, r0);
        assert(taken_row(folding(how, w.env), refs, columns, v, inc, rows[i], parts[i], !strict));
        reveal(taken_row);
        let at_ = hits(folding(how, w.env), refs, columns, v);
        assert(fit(g, s, r0));
        if at_.len() > 0 {
            let (h, new) = choose|h: int, new: Record|
                {
                    &&& 0 <= h < at_.len()
                    &&& parts[i] == seq![Tuple { row: new, behind: rows[i].behind }]
                    &&& #[trigger] looked(r0, new, stored(refs[at_[h]]), at_.len(), inc)
                };
            lemma_looked_fits(w, names, s, present, r0, new, stored(refs[at_[h]]), at_.len(), inc);
        } else {
            lemma_cleared(w, names, s, present, r0, k, fields[0]);
            lemma_cleared_count(r0, k);
        }
    }
    lemma_mapped_both(
        w,
        p,
        at,
        input,
        names,
        s,
        cond,
        file,
        fields,
        inc,
        span,
        keys,
        set,
        found,
        strict,
    );
    let end = |x: Tuple| ended(g, s.query, s.cols, span, fields, inc, said, x);
    let done = done_of(g, s.query, s.cols, span, fields, inc, said, parts);
    lemma_flat_map(parts, done, end);
    assert(table(w, p, at) == Ok::<Table, Stop>(done.flatten())) by {
        assert(found.map_values(
            |x: Tuple| ended(ground(w), s.query, s.cols, span, fields, inc, said, x),
        ) =~= found.map_values(end));
    }
}

/// The rows behind the nodes, by the parts that the input's rows give.
pub open spec fn done_of(
    g: Ground,
    query: Text,
    cols: Layout,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
    said: Seq<(Text, means::Term)>,
    parts: Seq<Table>,
) -> Seq<Table> {
    Seq::new(
        parts.len(),
        |i: int| parts[i].map_values(|x: Tuple| ended(g, query, cols, span, fields, inc, said, x)),
    )
}

/// What the table of the nodes holds in a run, where the input's rows are these.
#[verifier::spinoff_prover]
proof fn lemma_table(
    how: How,
    w: World,
    p: means::Plan,
    at: Scope,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    present: Set<Text>,
    cond: Predicate,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    keys: Seq<Term>,
    set: Seq<(String, Term)>,
    strict: bool,
)
    requires
        how.mode is Exact,
        flows(input, names, s, may),
        has_plans(w, names),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        looks(w, p, input, cond, file, keys, inc, set, strict),
        s.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        keys_all(how, cond, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|q: Asked, w: World, here: Scope, i: int|
            #![trigger (Place { query: s.query, cols: s.cols }).sees(q, w, here), set[i]]
            (Place { query: s.query, cols: s.cols }).sees(q, w, here) && counted_or_not(here.row)
                && 0 <= i < inc.len() ==> worth(
                w,
                set[i].1,
                here,
                if above(here.row, "$matches"@, 1) {
                    answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
                } else {
                    filled(here.row, held(i), inc[i])
                },
            ),
        plain_names(inc),
        keyed(fields, columns),
    ensures
        table(w, p, at) matches Ok(out) && sits(
            ground(w),
            behind_shape(s, present, inc),
            behind(
                may,
                lookup_stage(
                    file,
                    taking(how, fields, columns, inc, strict),
                    source_at(s.query, span),
                ),
            ),
            out,
        ),
{
    hide(sound);
    hide(field);
    hide(taken_row);
    hide(ended);
    let g = ground(w);
    assert((names.given)(g));
    let t = taking(how, fields, columns, inc, strict);
    let stripped = *p->Map_input;
    let said = stripped->Map_set;
    let read = *(*(*stripped->Map_input)->Apply_input)->Map_input;
    let place = at.part(0).part(0);
    lemma_gives_table(
        how,
        w,
        p,
        at,
        input,
        names,
        s,
        may,
        present,
        cond,
        file,
        fields,
        columns,
        inc,
        span,
        keys,
        set,
        strict,
    );
    let rows = table(w, read, place.part(0).part(0))->Ok_0;
    let parts = choose|parts: Seq<Table>|
        {
            &&& #[trigger] parts.len() == rows.len()
            &&& table(w, p, at) == Ok::<Table, Stop>(
                done_of(g, s.query, s.cols, span, fields, inc, said, parts).flatten(),
            )
            &&& forall|i: int|
                0 <= i < rows.len() ==> taken_row(
                    folding(how, w.env),
                    (g.env.references)(file),
                    columns,
                    keys_in(g, s.query, s.cols, fields, (#[trigger] rows[i]).row),
                    inc,
                    rows[i],
                    parts[i],
                    !strict,
                )
        };
    let refs = (g.env.references)(file);
    lemma_text_cells(g, w, file, columns);
    let done = done_of(g, s.query, s.cols, span, fields, inc, said, parts);
    let t_shape = behind_shape(s, present, inc);
    assert forall|i: int| 0 <= i < rows.len() implies all_alike(
        made_of(
            folding(how, w.env),
            refs,
            t,
            columns,
            keys_in(g, s.query, s.cols, fields, (#[trigger] rows[i]).row),
            event_of(g, s.query, s.cols, rows[i].row),
            |c: Text|
                row_answer(
                    g.env,
                    source_at(s.query, span),
                    c,
                    event_of(g, s.query, s.cols, rows[i].row),
                    fields,
                ),
        ),
        events(g, t_shape, done[i]),
    ) && (forall|x: int|
        0 <= x < done[i].len() ==> fit(g, t_shape, (#[trigger] done[i][x]).row)) by {
        assert(fit(g, s, rows[i].row));
        assert(taken_row(
            folding(how, w.env),
            refs,
            columns,
            keys_in(g, s.query, s.cols, fields, rows[i].row),
            inc,
            rows[i],
            parts[i],
            !strict,
        ));
        lemma_done_row(
            how,
            w,
            names,
            s,
            present,
            span,
            refs,
            t,
            fields,
            columns,
            inc,
            said,
            rows[i],
            parts[i],
            !strict,
        );
        let e = event_of(g, s.query, s.cols, rows[i].row);
        let a = |c: Text| row_answer(g.env, source_at(s.query, span), c, e, t.fields);
        let b = |c: Text| row_answer(g.env, source_at(s.query, span), c, e, fields);
        assert(a =~= b);
    }
    assert forall|g: Ground, a: Record, b: Record| #[trigger] (s.by)(g, a, b) by {}
    assert forall|i: int, x: int| 0 <= i < rows.len() && 0 <= x < done[i].len() implies fit(
        g,
        t_shape,
        (#[trigger] done[i][x]).row,
    ) by {
        assert(fit(g, s, rows[i].row));
    }
    lemma_stage_sits(how, g, s, t_shape, may, file, fields, columns, inc, span, rows, done, strict);
}

/// The cells of a lookup file hold one string each.
proof fn lemma_text_cells(g: Ground, w: World, file: Text, columns: Seq<Text>)
    requires
        g == ground(w),
        text_files(g),
        forall|k: int| 0 <= k < columns.len() ==> (#[trigger] columns[k]).len() > 0,
    ensures
        forall|j: int|
            0 <= j < (w.env.references)(file).len() ==> all_one(
                #[trigger] stored((w.env.references)(file)[j]),
            ),
        forall|j: int, k: int|
            0 <= j < rows_of(w, file).len() && 0 <= k < columns.len() ==> one_string(
                cell_of(#[trigger] rows_of(w, file)[j], #[trigger] columns[k]),
            ),
{
    let refs = (g.env.references)(file);
    assert forall|j: int, n: Text| 0 <= j < refs.len() implies one_string(
        #[trigger] value_at(stored(#[trigger] refs[j]), n),
    ) by {
        reveal(super::super::super::flow::text_files);
        assert(super::super::super::flow::a_text(value_at(stored(refs[j]), n)));
    }
    assert forall|j: int| 0 <= j < refs.len() implies all_one(#[trigger] stored(refs[j])) by {
        assert forall|n: Text| one_string(#[trigger] value_at(stored(refs[j]), n)) by {}
    }
    let file_of = rows_of(w, file);
    assert(file_of =~= refs.map_values(|r: Record| stored(r)));
    assert forall|j: int, k: int|
        0 <= j < file_of.len() && 0 <= k < columns.len() implies one_string(
        cell_of(#[trigger] file_of[j], #[trigger] columns[k]),
    ) by {
        assert(file_of[j] == stored(refs[j]));
        assert forall|n: Text| one_string(#[trigger] value_at(stored(refs[j]), n)) by {}
        lemma_cell(refs[j], columns[k]);
    }
}

/// Each of a flattened list is in one of the lists.
proof fn lemma_in_parts<T>(parts: Seq<Seq<T>>, x: int)
    requires
        0 <= x < parts.flatten().len(),
    ensures
        exists|i: int, y: int|
            0 <= i < parts.len() && 0 <= y < parts[i].len() && parts.flatten()[x]
                == #[trigger] parts[i][y],
    decreases parts.len(),
{
    assert(parts.len() > 0) by {
        if parts.len() == 0 {
            assert(parts.flatten() =~= Seq::<T>::empty());
        }
    }
    let less = parts.drop_last();
    assert(parts =~= less.push(parts.last()));
    less.lemma_flatten_push(parts.last());
    if x < less.flatten().len() {
        lemma_in_parts(less, x);
        let (i, y) = choose|i: int, y: int|
            0 <= i < less.len() && 0 <= y < less[i].len() && less.flatten()[x]
                == #[trigger] less[i][y];
        assert(parts[i][y] == less[i][y]);
    } else {
        let y = x - less.flatten().len();
        assert(parts[parts.len() - 1][y] == parts.flatten()[x]);
    }
}

/// A map of a flattened list maps each list.
proof fn lemma_flat_map<T>(parts: Seq<Seq<T>>, done: Seq<Seq<T>>, f: spec_fn(T) -> T)
    requires
        done.len() == parts.len(),
        forall|i: int| 0 <= i < parts.len() ==> #[trigger] done[i] == parts[i].map_values(f),
    ensures
        parts.flatten().map_values(f) == done.flatten(),
    decreases parts.len(),
{
    if parts.len() == 0 {
        assert(parts.flatten() =~= Seq::<T>::empty());
        assert(done.flatten() =~= Seq::<T>::empty());
        assert(parts.flatten().map_values(f) =~= done.flatten());
    } else {
        let (a, b) = (parts.drop_last(), done.drop_last());
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] b[i] == a[i].map_values(f) by {
            assert(b[i] == done[i] && a[i] == parts[i]);
        }
        lemma_flat_map(a, b, f);
        assert(parts =~= a.push(parts.last()));
        assert(done =~= b.push(done.last()));
        a.lemma_flatten_push(parts.last());
        b.lemma_flatten_push(done.last());
        assert(done[parts.len() - 1] == parts[parts.len() - 1].map_values(f));
        assert((a.flatten() + parts.last()).map_values(f) =~= a.flatten().map_values(f)
            + parts.last().map_values(f));
    }
}

/// Without the columns that hold values, a row holds what it held of the event.
proof fn lemma_cleared_holds(r0: Record, k: nat, c: Text)
    requires
        !own(c) || of_the_event(c),
    ensures
        value_at(cleared(r0, k), c) == value_at(r0, c),
{
    let no = Seq::<(Text, means::Term)>::empty();
    lemma_then_holds(r0, no, Seq::empty(), Seq::empty(), None, seq!["$matches"@] + helds(k), c);
    let gone = seq!["$matches"@] + helds(k);
    assert(!gone.contains(c)) by {
        reveal_strlit("$matches");
        reveal_strlit("$time");
        reveal_strlit("$arrived");
        reveal_strlit("$id");
        if gone.contains(c) {
            let i = choose|i: int| 0 <= i < gone.len() && gone[i] == c;
            if i == 0 {
                assert("$matches"@[1] == 'm' && "$matches"@.len() == 8);
                assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3);
                assert("$arrived"@[1] == 'a');
            } else {
                assert(gone[i] == held(i - 1));
                lemma_held(i - 1, i - 1);
            }
        }
    }
}

/// Without them a row has no count.
proof fn lemma_cleared_count(r0: Record, k: nat)
    ensures
        holding(cleared(r0, k), "$matches"@) is Missing,
{
    let no = Seq::<(Text, means::Term)>::empty();
    let gone = seq!["$matches"@] + helds(k);
    reveal_strlit("$matches");
    lemma_then_holds(r0, no, Seq::empty(), Seq::empty(), None, gone, "$matches"@);
    assert(gone[0] == "$matches"@);
    lemma_undotted_column(cleared(r0, k), "$matches"@);
}

/// A row without the columns that hold values is one of the input's flow still.
#[verifier::spinoff_prover]
proof fn lemma_cleared(
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    r0: Record,
    k: nat,
    field_: Text,
)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        field_.len() > 0,
    ensures
        fit(ground(w), s, cleared(r0, k)),
        field(asked(ground(w), s.query, s.cols, cleared(r0, k)), field_) == field(
            asked(ground(w), s.query, s.cols, r0),
            field_,
        ),
        one_string(field(asked(ground(w), s.query, s.cols, r0), field_)),
{
    hide(cleared);
    hide(fit);
    hide(field);
    let g = ground(w);
    let r1 = cleared(r0, k);
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(r1, c)
        == value_at(r0, c) by {
        lemma_cleared_holds(r0, k, c);
    }
    lemma_same_fit(w, names, s, present, r0, r1);
    let e1 = event_of(g, s.query, s.cols, r1);
    assert(e1(field_) == event_of(g, s.query, s.cols, r0)(field_));
    lemma_field_of_row(w, names, s, r0, field_);
}

/// A field of the input's event, as the pages say it and as a row holds it.
#[verifier::spinoff_prover]
proof fn lemma_field_of_row(w: World, names: Names, s: Shape, r0: Record, field_: Text)
    requires
        has_plans(w, names),
        forall|g: Ground| #[trigger] (names.given)(g) ==> super::super::super::flow::vendors(g),
        super::super::super::flow::vendors(ground(w)),
        fit(ground(w), s, r0),
        field_.len() > 0,
    ensures
        one_string(field(asked(ground(w), s.query, s.cols, r0), field_)),
{
    let g = ground(w);
    let here = Scope {
        row: r0,
        of: arbitrary(),
        params: Map::empty(),
        elements: Map::empty(),
        site: arbitrary(),
    };
    lemma_fit_sees(w, names, s, r0, here);
    lemma_field_seen(
        Place { query: s.query, cols: s.cols },
        asked(g, s.query, s.cols, r0),
        w,
        here,
        field_,
    );
}

/// A row that differs in columns of the module's own alone fits the flow as well, and is
/// the same event.
proof fn lemma_same_fit(
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    r0: Record,
    r1: Record,
)
    requires
        fit(ground(w), s, r0),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        forall|c: Text|
            !own(c) || of_the_event(c) ==> #[trigger] value_at(r1, c) == value_at(r0, c),
    ensures
        fit(ground(w), s, r1),
        alike(event_of(ground(w), s.query, s.cols, r1), event_of(ground(w), s.query, s.cols, r0)),
{
    let g = ground(w);
    let none = Seq::<(Text, bool)>::empty();
    assert(columns_of(none) =~= Seq::empty());
    assert(sets(r0, r1, none, Seq::empty())) by {
        assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(r1, c) == {
            let i = last_of(columns_of(none), c);
            if i >= 0 {
                Seq::<Value>::empty()[i]
            } else {
                value_at(r0, c)
            }
        } by {}
    }
    assert(sound(g, s.query, s.cols, r0));
    lemma_fields_set(g, s.query, s.cols, r0, r1, none, Seq::empty());
    assert(sets_in(s.cols, none) == s.cols) by {
        reveal_with_fuel(sets_in, 2);
    }
    let (a, b) = (event_of(g, s.query, s.cols, r1), event_of(g, s.query, s.cols, r0));
    assert forall|m: Text| m.len() > 0 implies #[trigger] a(m) == b(m) by {
        assert(with_all(b, none, Seq::empty())(m) == b(m));
    }
    assert(all_there(present, r1)) by {
        assert((s.also)(g, r0));
        assert forall|m: Text| #[trigger] present.contains(m) implies !(value_at(
            r1,
            column_of(m),
        ) is Missing) by {
            lemma_no_field_own(m);
        }
    }
}

proof fn lemma_looked_fits(
    w: World,
    names: Names,
    s: Shape,
    present: Set<Text>,
    r0: Record,
    ra: Record,
    f: Record,
    n: nat,
    inc: Seq<Text>,
)
    requires
        fit(ground(w), s, r0),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        looked(r0, ra, f, n, inc),
    ensures
        fit(ground(w), s, ra),
        holding(ra, "$matches"@) is Int,
{
    lemma_same_fit(w, names, s, present, r0, ra);
    reveal_strlit("$matches");
    lemma_undotted_column(ra, "$matches"@);
}

/// The two maps behind the apply choose the columns and take those held away.
proof fn lemma_ends(
    ra: Record,
    said: Seq<(Text, means::Term)>,
    inc: Seq<Text>,
    values: Seq<Value>,
    new: Record,
)
    requires
        said.len() == inc.len() == values.len(),
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] said[i]).0 == inc[i],
        new == set_on(
            set_on(
                ra,
                said,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values,
            ),
            Seq::empty(),
            None,
            means::Naming { names: seq!["$matches"@] + helds(inc.len()), like: Seq::empty() },
            Seq::empty(),
        ),
    ensures
        written(ra, new, inc, values),
{
    let none = means::Naming { names: Seq::empty(), like: Seq::empty() };
    let mid = set_on(ra, said, None, none, values);
    let gone = seq!["$matches"@] + helds(inc.len());
    let no = Seq::<(Text, means::Term)>::empty();
    assert forall|c: Text| !own(c) || of_the_event(c) implies #[trigger] value_at(new, c)
        == if last_of(inc, c) >= 0 {
        values[last_of(inc, c)]
    } else {
        value_at(ra, c)
    } by {
        lemma_then_holds(mid, no, Seq::empty(), Seq::empty(), None, gone, c);
        lemma_then_holds(ra, said, inc, values, None, Seq::empty(), c);
        assert(!gone.contains(c)) by {
            reveal_strlit("$matches");
            reveal_strlit("$time");
            reveal_strlit("$arrived");
            reveal_strlit("$id");
            if gone.contains(c) {
                let i = choose|i: int| 0 <= i < gone.len() && gone[i] == c;
                if i == 0 {
                    assert("$matches"@[1] == 'm' && "$matches"@.len() == 8);
                    assert("$time"@.len() == 5 && "$arrived"@.len() == 8 && "$id"@.len() == 3);
                    assert("$arrived"@[1] == 'a');
                } else {
                    assert(gone[i] == held(i - 1));
                    lemma_held(i - 1, i - 1);
                }
            }
        }
    }
}

/// The nodes of the step give what the lookup says.
#[verifier::spinoff_prover]
proof fn lemma_lookup(
    how: How,
    last: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    present: Set<Text>,
    cond: Predicate,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    keys: Seq<Term>,
    set: Seq<(String, Term)>,
    strict: bool,
)
    requires
        how.mode is Exact,
        flows(input, names, s, may),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks(
                w,
                p,
                input,
                cond,
                file,
                keys,
                inc,
                set,
                strict,
            ),
        s.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        s.cols.lists =~= Set::empty(),
        s.also == (|g: Ground, row: Record| all_there(present, row)),
        keys_all(how, cond, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|q: Asked, w: World, here: Scope, i: int|
            #![trigger (Place { query: s.query, cols: s.cols }).sees(q, w, here), set[i]]
            (Place { query: s.query, cols: s.cols }).sees(q, w, here) && counted_or_not(here.row)
                && 0 <= i < inc.len() ==> worth(
                w,
                set[i].1,
                here,
                if above(here.row, "$matches"@, 1) {
                    answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
                } else {
                    filled(here.row, held(i), inc[i])
                },
            ),
        plain_names(inc),
        keyed(fields, columns),
    ensures
        flows(
            last,
            names,
            behind_shape(s, present, inc),
            behind(
                may,
                lookup_stage(
                    file,
                    taking(how, fields, columns, inc, strict),
                    source_at(s.query, span),
                ),
            ),
        ),
{
    let shape = behind_shape(s, present, inc);
    let after = behind(
        may,
        lookup_stage(file, taking(how, fields, columns, inc, strict), source_at(s.query, span)),
    );
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(last, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && sits(ground(w), shape, after, rows)) by {
        assert(looks(w, p, input, cond, file, keys, inc, set, strict));
        lemma_table(
            how,
            w,
            p,
            at,
            input,
            names,
            s,
            may,
            present,
            cond,
            file,
            fields,
            columns,
            inc,
            span,
            keys,
            set,
            strict,
        );
    }
    reveal(table_of);
}

// ----- The keys, passed to the part run for each row -----
proof fn lemma_applies_keys(
    b: formal::Json,
    input: formal::Json,
    params: Seq<(String, Term)>,
    plan: formal::Json,
    optional: bool,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        is_node(
            b,
            "apply"@,
            seq![
                ("input"@, input),
                ("params"@, each_pair(params)),
                ("plan"@, plan),
                ("kind"@, kind_of(optional).formal()),
            ],
        ),
    ensures
        p matches means::Plan::Apply { input: read, params: said, plan: inner, left, max, .. }
            && says_plan(input, *read) && said.len() == params.len() && (forall|i: int|
            0 <= i < params.len() ==> (#[trigger] said[i]).0 == params[i].0@ && says_term(
                params[i].1.formal(),
                said[i].1,
            )) && says_plan(plan, *inner) && left == optional && max is None,
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    let of = seq![
        ("input"@, input),
        ("params"@, each_pair(params)),
        ("plan"@, plan),
        ("kind"@, kind_of(optional).formal()),
    ];
    lemma_node(b, "apply"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "params"@ && of[2].0 == "plan"@ && of[3].0 == "kind"@);
    lemma_apply_says(b, p);
    assert(opentide_semantics::canonical::get(b, "max"@) is None);
    assert(each_pair(params)->List_0.len() == params.len());
    assert forall|i: int| 0 <= i < params.len() implies #[trigger] each_pair(params)->List_0[i]
        == crate::made::pair(params[i]) by {}
    if let means::Plan::Apply { params: said, .. } = p {
        assert(opentide_semantics::canonical::get(b, "params"@) == Some(each_pair(params)));
        assert(crate::made::nodes::pairs_under(b, "params"@, said));
        assert(said.len() == params.len());
        assert forall|i: int| 0 <= i < params.len() implies (#[trigger] said[i]).0 == params[i].0@
            && says_term(params[i].1.formal(), said[i].1) by {
            assert(each_pair(params)->List_0[i] == crate::made::pair(params[i]));
        }
    }
}

/// The `apply` passes each key under the parameter of its number.
proof fn lemma_keys_passed(
    j_apply: formal::Json,
    j_clear: formal::Json,
    taken_: formal::Json,
    keys: Seq<Term>,
    params: Seq<(String, Term)>,
    strict: bool,
)
    requires
        keys.len() == params.len(),
        forall|i: int|
            0 <= i < keys.len() ==> (#[trigger] params[i]).0@ == param(i) && params[i].1 == keys[i],
        forall|q: means::Plan| #[trigger]
            says_plan(j_apply, q) ==> (q matches means::Plan::Apply {
                input: read,
                params: said,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(j_clear, *read)
                &&& left == !strict
                &&& max is None
                &&& said.len() == params.len()
                &&& forall|i: int|
                    0 <= i < said.len() ==> (#[trigger] said[i]).0 == params[i].0@ && says_term(
                        params[i].1.formal(),
                        said[i].1,
                    )
                &&& says_plan(taken_, *plan)
            }),
    ensures
        forall|q: means::Plan| #[trigger]
            says_plan(j_apply, q) ==> (q matches means::Plan::Apply {
                input: read,
                params: said,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(j_clear, *read)
                &&& left == !strict
                &&& max is None
                &&& params_of(said, keys)
                &&& says_plan(taken_, *plan)
            }),
{
    assert forall|q: means::Plan| #[trigger] says_plan(j_apply, q) implies (
    q matches means::Plan::Apply { input: read, params: said, plan, left, max, .. } && {
        &&& says_plan(j_clear, *read)
        &&& left == !strict
        &&& max is None
        &&& params_of(said, keys)
        &&& says_plan(taken_, *plan)
    }) by {
        if let means::Plan::Apply { params: said, .. } = q {
            assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] said[i]).0 == param(i)
                && says_term(keys[i].formal(), said[i].1) by {
                assert(said[i].0 == params[i].0@);
                assert(params[i].1 == keys[i]);
            }
        }
    }
}

// ----- The pages -----
/// The parameters of the calls of this form.
spec fn included_parameters() -> Seq<Text> {
    seq!["file"@, "field"@, "column"@, "include"@, "strict"@, "mode"@, "ignoreCase"@, "nrows"@]
}

proof fn lemma_not_written(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, included_parameters()),
        !included_parameters().contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(included_parameters().contains(args[0].0));
        assert forall|i: int| 0 <= i < rest.len() implies included_parameters().contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_not_written(rest, name);
    }
}

/// The lookup of this form.
pub open spec fn taking(
    how: How,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    strict: bool,
) -> Lookup {
    Lookup {
        fields: fields,
        columns: columns,
        mode: Mode::Exact,
        ignore_case: how.ignore,
        include: Include::Only(inc),
        nrows: match_rows(),
        strict,
    }
}

/// What the pages say of a `match()` of this form.
#[verifier::spinoff_prover]
proof fn lemma_says_included(
    how: How,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    after: Layout,
    strict: bool,
)
    requires
        call.name@ == "match"@,
        !call.stray,
        of_parameters(args_of(call), included_parameters()),
        once_each(args_of(call)),
        argument(args_of(call), "file"@) matches Some(a) && spelled(a) == Some(file),
        names_given(args_of(call), "field"@) == Some(fields),
        if argument(args_of(call), "column"@) is Some {
            names_given(args_of(call), "column"@) == Some(columns)
        } else {
            columns == fields
        },
        argument(args_of(call), "include"@) is Some,
        names_given(args_of(call), "include"@) == Some(inc),
        inc.len() > 0,
        !inc.contains("*"@),
        keyed(fields, columns),
        file.len() > 0,
        defined_table(query, file) is None,
        switch(args_of(call), "strict"@, true) == Some(strict),
        argument(args_of(call), "nrows"@) matches Some(a) ==> spelled(a) == Some("1"@),
        how.mode is Exact,
        super::usual_words::string_mode(args_of(call)),
        switch(args_of(call), "ignoreCase"@, false) == Some(how.ignore),
    ensures
        join_means(
            query,
            before,
            call,
            depth,
            lookup_stage(
                file,
                taking(how, fields, columns, inc, strict),
                source_at(query, call.at),
            ),
            after,
        ),
{
    reveal(super::usual_words::string_mode);
    let args = args_of(call);
    let eight = included_parameters();
    reveal_strlit("file");
    reveal_strlit("field");
    reveal_strlit("column");
    reveal_strlit("table");
    reveal_strlit("mode");
    reveal_strlit("glob");
    reveal_strlit("ignoreCase");
    reveal_strlit("include");
    reveal_strlit("nrows");
    reveal_strlit("strict");
    reveal_strlit("asArray");
    reveal_strlit("1");
    reveal_with_fuel(super::super::super::stages::read::orders::counted, 3);
    assert("1"@.drop_last() =~= Seq::<char>::empty());
    assert(super::super::super::stages::read::orders::counted("1"@) == Some(1nat));
    reveal_strlit("join");
    reveal_strlit("match");
    reveal_strlit("selfJoin");
    reveal_strlit("selfJoinFilter");
    assert("match"@ != "join"@) by {
        assert("match"@.len() != "join"@.len());
    }
    assert("match"@ != "selfJoin"@) by {
        assert("match"@.len() != "selfJoin"@.len());
    }
    assert("match"@ != "selfJoinFilter"@) by {
        assert("match"@.len() != "selfJoinFilter"@.len());
    }
    let others = seq!["table"@, "glob"@, "asArray"@];
    assert forall|k: int| 0 <= k < others.len() implies argument(
        args,
        #[trigger] others[k],
    ) is None by {
        assert(!eight.contains(others[k])) by {
            assert forall|i: int| 0 <= i < eight.len() implies eight[i] != others[k] by {
                assert(eight[i].len() != others[k].len() || eight[i][0] != others[k][0]);
            }
        }
        lemma_not_written(args, others[k]);
    }
    assert(argument(args, others[0]) is None);
    assert(argument(args, others[1]) is None);
    assert(argument(args, others[2]) is None);
    let parameters = seq![
        "column"@,
        "field"@,
        "file"@,
        "table"@,
        "glob"@,
        "ignoreCase"@,
        "include"@,
        "mode"@,
        "nrows"@,
        "strict"@,
    ];
    assert forall|k: int| 0 <= k < args.len() implies parameters.contains(
        (#[trigger] args[k]).0,
    ) by {
        assert(eight.contains(args[k].0));
        let j = choose|j: int| 0 <= j < eight.len() && eight[j] == args[k].0;
        assert(parameters[2] == eight[0] && parameters[1] == eight[1] && parameters[0] == eight[2]
            && parameters[6] == eight[3] && parameters[9] == eight[4] && parameters[7] == eight[5]
            && parameters[5] == eight[6] && parameters[8] == eight[7]);
    }
    assert(of_parameters(args, parameters));
    let rows = file_rows(file);
    assert(rows_tried(rows));
    reveal_with_fuel(super::super::super::stages::read::joins::match_says, 2);
    reveal_with_fuel(super::super::super::stages::read::joins::named_rows, 2);
}

// ----- What each node is read as -----
/// A `keep` of one row, whether the query states the number or not.
proof fn lemma_first_limited(
    b: formal::Json,
    input: formal::Json,
    order: Order,
    limit: formal::Json,
    p: means::Plan,
)
    requires
        limit == crate::made::nodes::by_whom(1u32.formal(), From::Default) || limit
            == 1u32.formal(),
        says_plan(b, p),
        order.0@.len() == 0,
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, limit),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
    ensures
        p matches means::Plan::Keep { input: q, n, per, order: said, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(1nat) && per.terms.len() == 0 && said == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(opentide_semantics::words::KeepTies::Pick) && past
            == means::Choice::Set(opentide_semantics::words::PastKeep::Cut),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("ties");
    reveal_strlit("past");
    let of = seq![
        ("input"@, input),
        ("n"@, limit),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    lemma_node(b, "keep"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "n"@ && of[2].0 == "per"@ && of[3].0 == "order"@);
    lemma_keep_says(b, p);
    assert(opentide_semantics::canonical::get(b, "list_key"@) is None);
    assert(opentide_semantics::canonical::get(b, "missing_key"@) is None);
    assert(opentide_semantics::canonical::get(b, "ties"@) is None);
    assert(opentide_semantics::canonical::get(b, "past"@) is None);
    lemma_count(1u32, p->Keep_n);
    lemma_order(order, p->Keep_order);
    assert(p->Keep_order->Set_0 =~= Seq::<means::OrderKey>::empty());
}

/// A `window` of all rows with one count.
#[verifier::spinoff_prover]
proof fn lemma_counting_node(
    b: formal::Json,
    input: formal::Json,
    order: Order,
    counted_: formal::Json,
    keys: Seq<Term>,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        keys.len() == 0,
        dressed(counted_, aggregate_json("$matches"@, Agg::Rows)),
        is_node(
            b,
            "window"@,
            seq![
                ("input"@, input),
                ("partition"@, each(keys)),
                ("order"@, order.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted_])),
            ],
        ),
    ensures
        p matches means::Plan::Window { input: q, partition, order: by, frame, before, after, aggs }
            && says_plan(input, *q) && partition.terms.len() == 0 && partition.missing is None
            && partition.list == means::Choice::Set(ListKey::Whole) && by == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && frame is All && before is None && after is None && aggs.len() == 1 && counts_rows(
            aggs[0],
            "$matches"@,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("partition");
    reveal_strlit("order");
    reveal_strlit("frame");
    reveal_strlit("aggs");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("reset");
    reveal_strlit("window");
    let of = seq![
        ("input"@, input),
        ("partition"@, each(keys)),
        ("order"@, order.formal()),
        ("frame"@, Frame::All.formal()),
        ("aggs"@, formal::Json::List(seq![counted_])),
    ];
    assert("input"@.len() == 5 && "order"@.len() == 5 && "frame"@.len() == 5);
    assert("input"@[0] == 'i' && "order"@[0] == 'o' && "frame"@[0] == 'f');
    assert("aggs"@.len() == 4 && "partition"@.len() == 9 && "node"@.len() == 4);
    assert("aggs"@[0] == 'a' && "node"@[0] == 'n');
    lemma_node(b, "window"@, of);
    assert(of[0].0 == "input"@ && of[1].0 == "partition"@ && of[2].0 == "order"@ && of[3].0
        == "frame"@ && of[4].0 == "aggs"@);
    assert(get(b, "missing_key"@) is None);
    assert(get(b, "list_key"@) is None);
    assert(get(b, "reset"@) is None);
    lemma_window_says(b, p);
    lemma_frame(Frame::All, p->Window_frame);
    lemma_order(order, p->Window_order);
    assert(p->Window_order->Set_0 =~= Seq::<means::OrderKey>::empty());
    let a = p->Window_aggs[0];
    assert(says_aggregate(seq![counted_][0], a));
    lemma_counting(counted_, "$matches"@, None, a);
}

/// The nodes that take one of the file's rows.
#[verifier::spinoff_prover]
proof fn lemma_takes(
    w: World,
    p: means::Plan,
    cond: Predicate,
    file: Text,
    columns: Seq<String>,
    b_ref: formal::Json,
    j_ref: formal::Json,
    b_filter: formal::Json,
    j_filter: formal::Json,
    b_window: formal::Json,
    j_window: formal::Json,
    counted_: formal::Json,
    keys: Seq<Term>,
    by: Order,
    b_keep: formal::Json,
    j_keep: formal::Json,
    order: Order,
    b_map: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
    inc: Seq<Text>,
    limit: formal::Json,
)
    requires
        limit == crate::made::nodes::by_whom(1u32.formal(), From::Default) || limit
            == 1u32.formal(),
        says_plan(b_map, p),
        is_node(
            b_ref,
            "reference"@,
            seq![("name"@, formal::Json::Str(file)), ("columns"@, each(columns))],
        ),
        forall|q: means::Plan| #[trigger] says_plan(j_ref, q) ==> says_plan(b_ref, q),
        forall|q: means::Plan| #[trigger]
            says_plan(b_filter, q) ==> (q matches means::Plan::Filter { input, condition }
                && says_plan(j_ref, *input) && says(cond.formal(), condition)),
        forall|q: means::Plan| #[trigger] says_plan(j_filter, q) ==> says_plan(b_filter, q),
        by.0@.len() == 0,
        keys.len() == 0,
        dressed(counted_, aggregate_json("$matches"@, Agg::Rows)),
        is_node(
            b_window,
            "window"@,
            seq![
                ("input"@, j_filter),
                ("partition"@, each(keys)),
                ("order"@, by.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted_])),
            ],
        ),
        forall|q: means::Plan| #[trigger] says_plan(j_window, q) ==> says_plan(b_window, q),
        order.0@.len() == 0,
        is_node(
            b_keep,
            "keep"@,
            seq![
                ("input"@, j_window),
                ("n"@, limit),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        forall|q: means::Plan| #[trigger] says_plan(j_keep, q) ==> says_plan(b_keep, q),
        is_node(
            b_map,
            "map"@,
            seq![("input"@, j_keep), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
        keep.len() == 0,
        says_columns(set, inc),
    ensures
        takes_one(w, p, cond, file, inc),
{
    lemma_projects(b_map, j_keep, set, keep, p);
    assert(keep.map_values(|n: String| n@) =~= Seq::<Text>::empty());
    let kept_plan = *p->Map_input;
    assert(says_plan(b_keep, kept_plan));
    lemma_first_limited(b_keep, j_window, order, limit, kept_plan);
    let window = *kept_plan->Keep_input;
    assert(says_plan(b_window, window));
    lemma_counting_node(b_window, j_filter, by, counted_, keys, window);
    let filtered = *window->Window_input;
    assert(says_plan(b_filter, filtered));
    let reference = *filtered->Filter_input;
    assert(says_plan(b_ref, reference));
    lemma_reference(b_ref, file, each(columns), reference);
    let said = p->Map_set;
    assert forall|i: int| 0 <= i < inc.len() implies #[trigger] said[i] == (
        held(i),
        means::Term::Field(inc[i], None),
    ) by {
        assert(set[i].0@ == held(i));
        assert(says_term(set[i].1.formal(), said[i].1));
    }
    let k = inc.len() as int;
    assert(set[k].0@ == "$matches"@);
    assert(says_term(set[k].1.formal(), said[k].1));
}

/// The terms by which the row's columns are taken.
pub open spec fn says_columns(set: Seq<(String, Term)>, inc: Seq<Text>) -> bool {
    &&& set.len() == inc.len() + 1
    &&& forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0@ == (if i < inc.len() {
            held(i)
        } else {
            "$matches"@
        }) && forall|x: means::Term| #[trigger]
            says_term(set[i].1.formal(), x) ==> x == means::Term::Field(
                if i < inc.len() {
                    inc[i]
                } else {
                    "$matches"@
                },
                None,
            )
}

/// The nodes over the input.
#[verifier::spinoff_prover]
proof fn lemma_nodes(
    w: World,
    p: means::Plan,
    input: formal::Json,
    cond: Predicate,
    file: Text,
    keys: Seq<Term>,
    inc: Seq<Text>,
    set: Seq<(String, Term)>,
    taken_: formal::Json,
    b_clear: formal::Json,
    j_clear: formal::Json,
    cleared_: Seq<String>,
    j_apply: formal::Json,
    b_set: formal::Json,
    b_drop: formal::Json,
    j_drop: formal::Json,
    gone: Seq<String>,
    strict: bool,
)
    requires
        says_plan(j_drop, p),
        forall|q: means::Plan| #[trigger] says_plan(j_drop, q) ==> says_plan(b_drop, q),
        is_node(
            b_drop,
            "map"@,
            seq![
                ("input"@, b_set),
                ("set"@, each_pair(Seq::<(String, Term)>::empty())),
                ("drop"@, each(gone)),
            ],
        ),
        is_node(b_set, "map"@, seq![("input"@, j_apply), ("set"@, each_pair(set))]),
        forall|q: means::Plan| #[trigger]
            says_plan(j_apply, q) ==> (q matches means::Plan::Apply {
                input: read,
                params,
                plan,
                left,
                max,
                ..
            } && {
                &&& says_plan(j_clear, *read)
                &&& left == !strict
                &&& max is None
                &&& params_of(params, keys)
                &&& says_plan(taken_, *plan)
            }),
        forall|q: means::Plan| #[trigger] says_plan(j_clear, q) ==> says_plan(b_clear, q),
        is_node(
            b_clear,
            "map"@,
            seq![
                ("input"@, input),
                ("set"@, each_pair(Seq::<(String, Term)>::empty())),
                ("drop"@, each(cleared_)),
            ],
        ),
        forall|q: means::Plan|
            #![trigger takes_one(w, q, cond, file, inc), says_plan(taken_, q)]
            says_plan(taken_, q) ==> takes_one(w, q, cond, file, inc),
        set.len() == inc.len(),
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] set[i]).0@ == inc[i],
        cleared_.len() == inc.len() + 1,
        cleared_[0]@ == "$matches"@,
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] cleared_[i + 1])@ == held(i),
        gone.len() == inc.len() + 1,
        gone[0]@ == "$matches"@,
        forall|i: int| 0 <= i < inc.len() ==> (#[trigger] gone[i + 1])@ == held(i),
    ensures
        looks(w, p, input, cond, file, keys, inc, set, strict),
{
    assert(says_plan(b_drop, p));
    lemma_drops(b_drop, b_set, gone, p);
    let names_gone = gone.map_values(|n: String| n@);
    assert(names_gone =~= seq!["$matches"@] + helds(inc.len())) by {
        assert forall|i: int| 0 <= i < names_gone.len() implies #[trigger] names_gone[i] == (seq![
            "$matches"@,
        ] + helds(inc.len()))[i] by {
            if i > 0 {
                assert(gone[(i - 1) + 1]@ == held(i - 1));
            }
        }
    }
    let chosen_ = *p->Map_input;
    assert(says_plan(b_set, chosen_));
    lemma_sets(b_set, j_apply, set, chosen_);
    let applied = *chosen_->Map_input;
    assert(says_plan(j_apply, applied));
    let clear = *applied->Apply_input;
    assert(says_plan(b_clear, clear));
    lemma_drops(b_clear, input, cleared_, clear);
    assert(cleared_.map_values(|n: String| n@) =~= seq!["$matches"@] + helds(inc.len())) by {
        assert forall|i: int| 0 <= i < cleared_.len() implies cleared_[i]@ == #[trigger] (seq![
            "$matches"@,
        ] + helds(inc.len()))[i] by {
            if i > 0 {
                assert(cleared_[(i - 1) + 1]@ == held(i - 1));
            }
        }
    }
    assert(says_plan(taken_, *applied->Apply_plan));
    assert(takes_one(w, *applied->Apply_plan, cond, file, inc));
    let said = chosen_->Map_set;
    assert forall|i: int| 0 <= i < inc.len() implies (#[trigger] said[i]).0 == inc[i] && says_term(
        set[i].1.formal(),
        said[i].1,
    ) by {
        assert(set[i].0@ == inc[i]);
    }
}

/// Whether a term is what is chosen for one column, on every row that sees what is asked.
#[verifier::opaque]
spec fn chooses_one(
    l: Lowerer<'_>,
    cols: super::super::super::Columns,
    term: Term,
    span: ByteSpan,
    fields: Seq<Text>,
    column: Text,
    i: int,
) -> bool {
    forall|q: Asked, w: World, here: Scope|
        #![trigger l.place(cols).sees(q, w, here)]
        l.place(cols).sees(q, w, here) && counted_or_not(here.row) ==> worth(
            w,
            term,
            here,
            if above(here.row, "$matches"@, 1) {
                answer(w.env, "match row"@, asked_inputs(q, span, column, fields))
            } else {
                filled(here.row, held(i), column)
            },
        )
}

/// The same of the term of each column.
spec fn chooses_all(
    l: Lowerer<'_>,
    cols: super::super::super::Columns,
    set: Seq<(String, Term)>,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
) -> bool {
    forall|i: int|
        0 <= i < set.len() ==> chooses_one(l, cols, (#[trigger] set[i]).1, span, fields, inc[i], i)
}

} // verus!

/// The name of the parameter that passes the key number `i`.
#[verus_spec(r =>
    ensures
        r@ == param(i as int),
)]
fn key_name(i: usize) -> String {
    let mut name = "key".to_owned();
    crate::eql::value::decimal(i as u64, &mut name);
    proof! {
        reveal_strlit("key");
        assert(name@ =~= param(i as int));
    }
    name
}

/// The name of the column that holds the row's value of the column number `i`.
#[verus_spec(r =>
    ensures
        r@ == held(i as int),
)]
fn held_name(i: usize) -> String {
    let mut name = "$m".to_owned();
    crate::eql::value::decimal(i as u64, &mut name);
    proof! {
        reveal_strlit("$m");
        assert(name@ =~= held(i as int));
    }
    name
}

/// Whether every name has a character.
#[verus_spec(r =>
    ensures
        r ==> forall|k: int| 0 <= k < of@.len() ==> (#[trigger] of@[k])@.len() > 0,
)]
pub(super) fn all_named(of: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] of@[k])@.len() > 0,
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str().unicode_len() == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether a name is one of some.
#[verus_spec]
fn among(name: &str, of: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of@.len(),
        decreases of@.len() - i,
    ))]
    while i < of.len() {
        if of[i].as_str() == name {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether a name may be one of `include`'s here.
#[verus_spec(r =>
    ensures
        r ==> plain_name(name@) && name@ != "*"@,
)]
fn takes_name(name: &str, fields: &[String], columns: &[String]) -> bool {
    name.unicode_len() > 0
        && name.get_char(0) != '$'
        && name.get_char(0) != '@'
        && !among(name, fields)
        && !among(name, columns)
        && name != "*"
}

/// Whether each of the names that `include` names may be one here.
#[verus_spec(r =>
    ensures
        r ==> plain_names(texts_of(include@)) && !texts_of(include@).contains("*"@),
)]
fn all_take(include: &[String], fields: &[String], columns: &[String]) -> bool {
    proof_decl! { let ghost inc = texts_of(include@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= include@.len(),
            inc == texts_of(include@),
            forall|k: int| 0 <= k < i ==> plain_name(#[trigger] inc[k]) && inc[k] != "*"@,
        decreases include@.len() - i,
    ))]
    while i < include.len() {
        proof! { assert(inc[i as int] == include@[i as int]@); }
        if !takes_name(include[i].as_str(), fields, columns) {
            return false;
        }
        i += 1;
    }
    true
}

/// The columns that hold a row's values and the count of the rows, to take off.
#[verus_spec(r =>
    requires
        n < usize::MAX,
    ensures
        r@.len() == n + 1,
        r@[0]@ == "$matches"@,
        forall|k: int| 0 <= k < n ==> (#[trigger] r@[k + 1])@ == held(k),
)]
fn held_list(n: usize) -> Vec<String> {
    let mut gone: Vec<String> = vec!["$matches".to_owned()];
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= n,
            n < usize::MAX,
            gone@.len() == i + 1,
            gone@[0]@ == "$matches"@,
            forall|k: int| 0 <= k < i ==> (#[trigger] gone@[k + 1])@ == held(k),
        decreases n - i,
    ))]
    while i < n {
        gone.push(held_name(i));
        i += 1;
    }
    gone
}

/// The columns that `include` names, set.
#[verus_spec(
    ensures
        final(cols).layout() == sets_in(old(cols).layout(), fields_to(texts_of(include@))),
        final(cols).kept() == (
            old(cols).kept().0.difference(texts_of(include@).to_set()),
            old(cols).kept().1,
            old(cols).kept().2,
        ),
)]
fn set_included(cols: &mut super::super::super::Columns, include: &[String]) {
    proof_decl! {
        let ghost inc = texts_of(include@);
        let ghost to = fields_to(inc);
        let ghost (was, present) = (cols.layout(), cols.kept().0);
        let ghost (second, third) = (cols.kept().1, cols.kept().2);
    }
    let mut i = 0;
    proof! {
        assert(to.take(0) =~= Seq::empty());
        assert(present.difference(inc.take(0).to_set()) =~= present) by {
            assert(inc.take(0) =~= Seq::empty());
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= include@.len(),
            inc == texts_of(include@),
            to == fields_to(inc),
            cols.layout() == sets_in(was, to.take(i as int)),
            cols.kept() == (present.difference(inc.take(i as int).to_set()), second, third),
        decreases include@.len() - i,
    ))]
    while i < include.len() {
        cols.set(include[i].as_str(), false);
        proof! {
            assert(inc[i as int] == include@[i as int]@);
            assert(to.take(i + 1).drop_last() =~= to.take(i as int));
            assert(to.take(i + 1).last() == (include@[i as int]@, false));
            reveal_with_fuel(sets_in, 2);
            assert(inc.take(i + 1) =~= inc.take(i as int).push(inc[i as int]));
            inc.take(i as int).lemma_push_to_set_commute(inc[i as int]);
            assert(present.difference(inc.take(i as int).to_set()).remove(inc[i as int])
                =~= present.difference(inc.take(i + 1).to_set()));
        }
        i += 1;
    }
    proof! {
        assert(inc.take(include@.len() as int) =~= inc);
        assert(to.take(include@.len() as int) =~= to);
    }
}

verus! {

/// Columns that are set leave no name standing for an element where none did.
proof fn lemma_sets_keep(cols: Layout, to: Seq<(Text, bool)>)
    requires
        cols.elements == Map::<Text, Text>::empty(),
    ensures
        sets_in(cols, to).elements == Map::<Text, Text>::empty(),
    decreases to.len(),
{
    reveal_with_fuel(sets_in, 2);
    if to.len() > 0 {
        lemma_sets_keep(cols, to.drop_last());
        let before = sets_in(cols, to.drop_last());
        assert(super::super::super::flow::columns::set_in(before, to.last().0, to.last().1).elements
            =~= Map::<Text, Text>::empty());
    }
}

/// The nodes that `looked_nodes` makes, over a flow, are the flow behind the lookup.
#[verifier::spinoff_prover]
proof fn lemma_built(
    how: How,
    l: Lowerer<'_>,
    cols: super::super::super::Columns,
    shape: Shape,
    was: May,
    present: Set<Text>,
    input: formal::Json,
    last: formal::Json,
    file_: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    inc: Seq<Text>,
    span: ByteSpan,
    strict: bool,
)
    requires
        how.mode is Exact,
        flows(input, l.plans(), shape, was),
        shape.query == l.query@,
        shape.cols == cols.layout(),
        shape.by == super::super::super::flow::ways::by_keys(Seq::empty(), false),
        shape.cols.lists =~= Set::empty(),
        shape.also == (|g: Ground, row: Record| all_there(present, row)),
        plain_names(inc),
        keyed(fields, columns),
        exists|cond: Predicate, keys: Seq<Term>, set: Seq<(String, Term)>|
            #![trigger keys_all(how, cond, columns), chooses_all(l, cols, set, span, fields, inc), all_worth(l.plans(), l.query@, cols.layout(), keys, fields)]
            {
                &&& keys_all(how, cond, columns)
                &&& all_worth(l.plans(), l.query@, cols.layout(), keys, fields)
                &&& chooses_all(l, cols, set, span, fields, inc)
                &&& set.len() == inc.len()
                &&& forall|w: World, p: means::Plan| #[trigger]
                    says_plan(last, p) && #[trigger] has_plans(w, l.plans()) ==> looks(
                        w,
                        p,
                        input,
                        cond,
                        file_,
                        keys,
                        inc,
                        set,
                        strict,
                    )
            },
    ensures
        flows(
            last,
            l.plans(),
            behind_shape(shape, present, inc),
            behind(
                was,
                lookup_stage(
                    file_,
                    taking(how, fields, columns, inc, strict),
                    source_at(shape.query, span),
                ),
            ),
        ),
{
    let plans = l.plans();
    lemma_plans_vendors(l);
    lemma_plans_files(l);
    let (cond, keys, set) = choose|cond: Predicate, keys: Seq<Term>, set: Seq<(String, Term)>|
        #![trigger keys_all(how, cond, columns), chooses_all(l, cols, set, span, fields, inc), all_worth(l.plans(), l.query@, cols.layout(), keys, fields)]
        {
            &&& keys_all(how, cond, columns)
            &&& all_worth(plans, l.query@, cols.layout(), keys, fields)
            &&& chooses_all(l, cols, set, span, fields, inc)
            &&& set.len() == inc.len()
            &&& forall|w: World, p: means::Plan| #[trigger]
                says_plan(last, p) && #[trigger] has_plans(w, plans) ==> looks(
                    w,
                    p,
                    input,
                    cond,
                    file_,
                    keys,
                    inc,
                    set,
                    strict,
                )
        };
    lemma_chooses_tells(l, cols, set, span, fields, inc);
    assert forall|q: Asked, w: World, here: Scope, i: int|
        #![trigger (Place { query: shape.query, cols: shape.cols }).sees(q, w, here), set[i]]
        (Place { query: shape.query, cols: shape.cols }).sees(q, w, here) && counted_or_not(
            here.row,
        ) && 0 <= i < inc.len() implies worth(
        w,
        set[i].1,
        here,
        if above(here.row, "$matches"@, 1) {
            answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
        } else {
            filled(here.row, held(i), inc[i])
        },
    ) by {
        assert(l.place(cols).sees(q, w, here));
    }
    lemma_lookup(
        how,
        last,
        input,
        plans,
        shape,
        was,
        present,
        cond,
        file_,
        fields,
        columns,
        inc,
        span,
        keys,
        set,
        strict,
    );
}

} // verus!

/// What the nodes of the step are made from.
#[cfg_attr(verus_keep_ghost, verus_verify)]
struct LookedUp<'a> {
    field: &'a [String],
    column: &'a [String],
    file: &'a str,
    include: &'a [String],
    fields: &'a [String],
    strict: bool,
    stated: bool,
    ignore: bool,
}

#[verus_verify]
impl Lowerer<'_> {
    /// Each field's value as a parameter of its number, and each column's test against it.
    #[verus_spec(r =>
        requires
            fields@.len() == columns@.len() > 0,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r.0@.len() == fields@.len(),
            r.1@.len() == fields@.len(),
            forall|i: int|
                0 <= i < fields@.len() ==> (#[trigger] r.0@[i]).0@ == param(i) && forall|
                    w: World,
                    q: Asked,
                    s: Scope,
                |
                    #[trigger] old(self).place(*cols).sees(q, w, s) ==> worth(
                        w,
                        r.0@[i].1,
                        s,
                        field(q, fields@[i]@),
                    ),
            forall|i: int|
                0 <= i < fields@.len() ==> keys_as(
                    How { mode: mode_of(mode.0, mode.1), ignore: ignore },
                    #[trigger] r.1@[i],
                    param(i),
                    columns@[i]@,
                ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn keys_of(
        &mut self,
        fields: &[String],
        columns: &[String],
        cols: &super::super::super::Columns,
        mode: (bool, bool),
        ignore: bool,
        at: ByteSpan,
    ) -> (Vec<(String, Term)>, Vec<Predicate>) {
        let mut params: Vec<(String, Term)> = Vec::new();
        let mut tests: Vec<Predicate> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= fields@.len(),
                fields@.len() == columns@.len(),
                self.query == old(self).query,
                self.depth == old(self).depth,
                self.plans() == old(self).plans(),
                params@.len() == i,
                tests@.len() == i,
                forall|k: int|
                    0 <= k < i ==> (#[trigger] params@[k]).0@ == param(k) && forall|
                        w: World,
                        q: Asked,
                        s: Scope,
                    |
                        #[trigger] old(self).place(*cols).sees(q, w, s) ==> worth(
                            w,
                            params@[k].1,
                            s,
                            field(q, fields@[k]@),
                        ),
                forall|k: int|
                    0 <= k < i ==> keys_as(
                        How { mode: mode_of(mode.0, mode.1), ignore: ignore },
                        #[trigger] tests@[k],
                        param(k),
                        columns@[k]@,
                    ),
            decreases fields@.len() - i,
        ))]
        while i < fields.len() {
            let (key, _) = self.read(fields[i].as_str(), cols, at);
            let name = key_name(i);
            let test = if mode.1 {
                self.glob_key(name.as_str(), columns[i].as_str(), ignore, at)
            } else if mode.0 {
                self.cidr_key(name.as_str(), columns[i].as_str(), at)
            } else if ignore {
                self.folded_key(name.as_str(), columns[i].as_str(), at)
            } else {
                self.exact_key(name.as_str(), columns[i].as_str(), at)
            };
            tests.push(test);
            params.push((name, key));
            i += 1;
        }
        (params, tests)
    }

    /// The input's rows that the lookup gives a row for, with the keys passed in.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
                p matches means::Plan::Apply { input: read, params: said, plan, left, max, .. } && {
                    &&& says_plan(main.formal(), *read)
                    &&& left == !strict
                    &&& max is None
                    &&& said.len() == params@.len()
                    &&& forall|i: int|
                        0 <= i < said.len() ==> (#[trigger] said[i]).0 == params@[i].0@
                            && says_term(params@[i].1.formal(), said[i].1)
                    &&& says_plan(inner.formal(), *plan)
                }),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn kept_keys(
        &self,
        main: Plan,
        params: Vec<(String, Term)>,
        inner: Plan,
        strict: bool,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (from, taken, params_said) = (main.formal(), inner.formal(), params@);
        }
        let applied = main.apply(params, inner, !strict);
        proof_decl! { let ghost b_apply = applied.formal(); }
        let applied = placed::plan(&self.s, applied, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(applied.formal(), p) implies (
            p matches means::Plan::Apply { input: read, params: said, plan, left, max, .. } && {
                &&& says_plan(from, *read)
                &&& left == !strict
                &&& max is None
                &&& said.len() == params_said.len()
                &&& forall|i: int|
                    0 <= i < said.len() ==> (#[trigger] said[i]).0 == params_said[i].0@
                        && says_term(params_said[i].1.formal(), said[i].1)
                &&& says_plan(taken, *plan)
            }) by {
                assert(says_plan(b_apply, p));
                lemma_applies_keys(b_apply, from, params_said, taken, !strict, p);
            }
        }
        applied
    }

    /// The test that every key's column holds what was passed in for it.
    #[verus_spec(r =>
        with Ghost(h): Ghost<How>, Ghost(columns): Ghost<Seq<Text>>,
        requires
            tests@.len() == columns.len() > 0,
            forall|i: int|
                0 <= i < tests@.len() ==> keys_as(h, #[trigger] tests@[i], param(i), columns[i]),
        ensures
            keys_all(h, r, columns),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn all_keys(&self, tests: Vec<Predicate>, at: ByteSpan) -> Predicate {
        let mut tests = tests;
        proof_decl! { let ghost all = tests@; }
        if tests.len() == 1 {
            let one_ = tests.remove(0);
            proof! {
                assert(one_ == all[0]);
                lemma_one_key(h, one_, columns);
            }
            one_
        } else {
            let made = Predicate::all(tests);
            proof_decl! { let ghost made_said = made; }
            let test = placed::put(&self.s, made, at);
            proof! {
                assert forall|p: means::Predicate| #[trigger] says(test.formal(), p) implies (
                p matches means::Predicate::All(ps) && crate::made::each_says(all, ps)) by {
                    assert(says(made_said.formal(), p));
                }
                lemma_every_key(h, test, all, columns);
            }
            test
        }
    }

    /// The nodes of the step, behind a plan.
    #[verus_spec(r =>
        requires
            staged(*flow),
            of.include@.len() < usize::MAX,
            plain_names(texts_of(of.include@)),
            keyed(texts_of(of.field@), texts_of(of.column@)),
            of.field@.len() < usize::MAX,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            exists|cond: Predicate, keys: Seq<Term>, set: Seq<(String, Term)>|
                #![trigger keys_all(How { mode: Mode::Exact, ignore: of.ignore }, cond, texts_of(of.column@)), chooses_all(*final(self), flow.cols, set, call.at, texts_of(of.fields@), texts_of(of.include@)), all_worth(old(self).plans(), old(self).query@, flow.cols.layout(), keys, texts_of(of.field@))]
                {
                    &&& keys_all(How { mode: Mode::Exact, ignore: of.ignore }, cond, texts_of(of.column@))
                    &&& all_worth(
                        old(self).plans(),
                        old(self).query@,
                        flow.cols.layout(),
                        keys,
                        texts_of(of.field@),
                    )
                    &&& chooses_all(
                        *final(self),
                        flow.cols,
                        set,
                        call.at,
                        texts_of(of.fields@),
                        texts_of(of.include@),
                    )
                    &&& set.len() == of.include@.len()
                    &&& forall|w: World, p: means::Plan| #[trigger]
                        says_plan(r.formal(), p) && #[trigger] has_plans(w, old(self).plans())
                            ==> looks(
                            w,
                            p,
                            main.formal(),
                            cond,
                            of.file@,
                            keys,
                            texts_of(of.include@),
                            set,
                            of.strict,
                        )
                },
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn looked_nodes(
        &mut self,
        call: &Call,
        flow: &Flow,
        main: Plan,
        of: &LookedUp<'_>,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! {
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost inc = texts_of(of.include@);
            let ghost input = main.formal();
        }
        let cleared_names = held_list(of.include.len());
        let gone = held_list(of.include.len());
        proof_decl! { let ghost (cleared_said, gone_said) = (cleared_names@, gone@); }
        let main = main.without(cleared_names);
        proof_decl! { let ghost b_clear = main.formal(); }
        let main = placed::plan(&self.s, main, at);
        proof_decl! { let ghost j_clear = main.formal(); }

        let (params, tests) = self.keys_of(
            of.field,
            of.column,
            &flow.cols,
            (false, false),
            of.ignore,
            at,
        );
        proof_decl! {
            let ghost (fields, columns) = (texts_of(of.field@), texts_of(of.column@));
            let ghost keys = Seq::new(params@.len(), |i: int| params@[i].1);
            let ghost params_said = params@;
            let ghost all = tests@;
        }
        proof_decl! { let ghost how = How { mode: Mode::Exact, ignore: of.ignore }; }
        proof_with! { Ghost(how), Ghost(columns) }
        let test = self.all_keys(tests, at);
        proof_decl! { let ghost cond = test; }
        let inner = self.one_counted_of(of.file, of.column, of.include, test, at, of.stated);
        proof_decl! { let ghost taken_ = inner.formal(); }
        let applied = self.kept_keys(main, params, inner, of.strict, at);
        proof_decl! { let ghost j_apply = applied.formal(); }

        let set = self.chosen_terms(call, flow, of.include, of.fields, at);
        proof_decl! { let ghost set_said = set@; }
        let chosen_ = applied.map(set);
        proof_decl! { let ghost b_set = chosen_.formal(); }
        let dropped = chosen_.without(gone);
        proof_decl! { let ghost b_drop = dropped.formal(); }
        let made = placed::plan(&self.s, dropped, at);
        proof! {
            let last = made.formal();
            assert forall|i: int| 0 <= i < keys.len() implies worth_there(
                plans,
                query,
                flow.cols.layout(),
                #[trigger] keys[i],
                field_of(fields[i]),
            ) by {
                assert(params_said[i].1 == keys[i]);
                assert(fields[i] == of.field@[i]@);
                lemma_worth_there(plans, query, flow.cols.layout(), keys[i], field_of(fields[i]));
            }
            assert(keys.len() == fields.len());
            lemma_keys_passed(j_apply, j_clear, taken_, keys, params_said, of.strict);
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(last, p) && #[trigger] has_plans(w, plans) implies looks(
                w,
                p,
                input,
                cond,
                of.file@,
                keys,
                inc,
                set_said,
                of.strict,
            ) by {
                lemma_nodes(w, p, input, cond, of.file@, keys, inc, set_said, taken_, b_clear, j_clear, cleared_said, j_apply, b_set, b_drop, last, gone_said, of.strict);
            }
            assert(keys_all(how, cond, texts_of(of.column@)));
            assert(all_worth(plans, query, flow.cols.layout(), keys, texts_of(of.field@)));
        }
        made
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// For each name that `include` names, the value that is chosen for it.
    #[verus_spec(r =>
        ensures
            r@.len() == include@.len(),
            forall|k: int| 0 <= k < r@.len() ==> (#[trigger] r@[k]).0@ == texts_of(include@)[k],
            chooses_all(*self, flow.cols, r@, call.at, texts_of(fields@), texts_of(include@)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn chosen_terms(
        &self,
        call: &Call,
        flow: &Flow,
        include: &[String],
        fields: &[String],
        at: ByteSpan,
    ) -> Vec<(String, Term)> {
        proof_decl! { let ghost inc = texts_of(include@); }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= include@.len(),
                inc == texts_of(include@),
                set@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == inc[k],
                chooses_all(*self, flow.cols, set@, call.at, texts_of(fields@), inc),
            decreases include@.len() - i,
        ))]
        while i < include.len() {
            let asked_ = self.asked_row(call, flow, include[i].as_str(), fields, true, at);
            let more = self.more_rows("$matches", 1, at);
            let found = held_name(i);
            let value = self.chosen_column(more, asked_, found.as_str(), include[i].as_str(), at);
            proof_decl! { let ghost was_set = set@; }
            proof! { assert(inc[i as int] == include@[i as int]@); }
            set.push((include[i].clone(), value));
            proof! {
                lemma_chooses_one(*self, flow.cols, call.at, texts_of(fields@), inc[i as int], i as int, more, asked_, value);
                assert forall|k: int| 0 <= k < set@.len() implies chooses_one(
                    *self,
                    flow.cols,
                    (#[trigger] set@[k]).1,
                    call.at,
                    texts_of(fields@),
                    inc[k],
                    k,
                ) by {
                    if k < i {
                        assert(set@[k] == was_set[k]);
                    }
                }
            }
            i += 1;
        }
        set
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// The plan that takes one of the rows of the file that the test takes, with the
    /// columns that `include` names and the number of the rows.
    #[verus_spec(r =>
        requires
            columns@.len() < usize::MAX,
            includes@.len() < usize::MAX,
        ensures
            forall|w: World, p: means::Plan|
                #![trigger takes_one(w, p, test, file@, texts_of(includes@)), says_plan(r.formal(), p)]
                says_plan(r.formal(), p) ==> takes_one(w, p, test, file@, texts_of(includes@)),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the steps of one lowering, with the ghost names that its proof reads"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn one_counted_of(
        &self,
        file: &str,
        columns: &[String],
        includes: &[String],
        test: Predicate,
        at: ByteSpan,
        stated: bool,
    ) -> Plan {
        proof_decl! { let ghost (cond, inc) = (test, texts_of(includes@)); }
        let mut held_columns: Vec<String> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= columns@.len(),
            decreases columns@.len() - c,
        ))]
        while c < columns.len() {
            held_columns.push(columns[c].clone());
            c += 1;
        }
        let mut set: Vec<(String, Term)> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= includes@.len(),
                inc == texts_of(includes@),
                set@.len() == i,
                forall|k: int| 0 <= k < i ==> (#[trigger] set@[k]).0@ == held(k) && forall|x: means::Term| #[trigger]
                    says_term(set@[k].1.formal(), x) ==> x == means::Term::Field(inc[k], None),
            decreases includes@.len() - i,
        ))]
        while i < includes.len() {
            held_columns.push(includes[i].clone());
            let made = Term::field(includes[i].as_str(), None);
            proof_decl! { let ghost field_made = made; }
            let taken_ = placed::plain_term(&self.s, made, at);
            proof! {
                assert(inc[i as int] == includes@[i as int]@);
                assert forall|x: means::Term| #[trigger] says_term(taken_.formal(), x) implies x
                    == means::Term::Field(inc[i as int], None) by {
                    assert(says_term(field_made.formal(), x));
                }
            }
            set.push((held_name(i), taken_));
            i += 1;
        }
        let made = Term::field("$matches", None);
        proof_decl! { let ghost count_made = made; }
        let count = placed::plain_term(&self.s, made, at);
        proof! {
            assert forall|x: means::Term| #[trigger] says_term(count.formal(), x) implies x
                == means::Term::Field("$matches"@, None) by {
                assert(says_term(count_made.formal(), x));
            }
        }
        set.push(("$matches".to_owned(), count));
        proof_decl! { let ghost set_said = set@; }
        proof! {
            assert(says_columns(set_said, inc)) by {
                assert forall|k: int| 0 <= k < set_said.len() implies (#[trigger] set_said[k]).0@ == (
                if k < inc.len() {
                    held(k)
                } else {
                    "$matches"@
                }) && forall|x: means::Term| #[trigger]
                    says_term(set_said[k].1.formal(), x) ==> x == means::Term::Field(
                        if k < inc.len() {
                            inc[k]
                        } else {
                            "$matches"@
                        },
                        None,
                    ) by {}
            }
        }

        proof_decl! { let ghost columns_said = held_columns@; }
        let rows = Plan::reference(file, held_columns);
        proof_decl! { let ghost b_ref = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost j_ref = rows.formal(); }

        let met = rows.filter(test);
        proof_decl! { let ghost b_filter = met.formal(); }
        let met = placed::plan(&self.s, met, at);
        proof_decl! { let ghost j_filter = met.formal(); }

        let counted_ = Aggregate::new("$matches", Agg::Rows);
        let counted_ = counted_.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost counted_json = counted_.formal(); }
        let aggs = vec![counted_];
        proof_decl! { let ghost aggs_listed = aggs@; }
        let keys: Keys<Term> = Keys::None;
        proof_decl! { let ghost listed_keys = keys.of(); }
        let by = Order(Vec::new());
        proof_decl! { let ghost by_said = by; }
        let numbered = met.window(keys, by, Frame::All, aggs);
        proof_decl! { let ghost b_window = numbered.formal(); }
        proof! {
            assert(each(aggs_listed) == formal::Json::List(seq![counted_json])) by {
                assert(each(aggs_listed)->List_0 =~= seq![counted_json]);
            }
            assert(seq![("input"@, j_filter), ("partition"@, each(listed_keys))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, by_said.formal())] + seq![("frame"@, Frame::All.formal())]
                + seq![("aggs"@, each(aggs_listed))] =~= seq![
                ("input"@, j_filter),
                ("partition"@, each(listed_keys)),
                ("order"@, by_said.formal()),
                ("frame"@, Frame::All.formal()),
                ("aggs"@, formal::Json::List(seq![counted_json])),
            ]);
        }
        let numbered = placed::plan(&self.s, numbered, at);
        proof_decl! { let ghost j_window = numbered.formal(); }

        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let most = if stated {
            Limit::stated(1u32)
        } else {
            Limit::by(From::Default, 1u32)
        };
        proof_decl! { let ghost limit = most.formal(); }
        let first = numbered.keep(most, Keys::None, order);
        proof_decl! { let ghost b_keep = first.formal(); }
        proof! {
            assert(seq![("input"@, j_window), ("n"@, limit), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, j_window),
                ("n"@, limit),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]);
        }
        let first = placed::plan(&self.s, first, at);
        proof_decl! { let ghost j_keep = first.formal(); }

        let none: Vec<String> = Vec::new();
        proof_decl! { let ghost none_said = none@; }
        let taken_ = first.project(set, none);
        proof_decl! { let ghost b_map = taken_.formal(); }
        let taken_ = placed::plan(&self.s, taken_, at);
        proof! {
            assert forall|w: World, p: means::Plan|
                #![trigger takes_one(w, p, cond, file@, inc), says_plan(taken_.formal(), p)]
                says_plan(taken_.formal(), p) implies takes_one(w, p, cond, file@, inc) by {
                assert(says_plan(b_map, p));
                lemma_takes(w, p, cond, file@, columns_said, b_ref, j_ref, b_filter, j_filter, b_window, j_window, counted_json, listed_keys, by_said, b_keep, j_keep, no_keys, b_map, set_said, none_said, inc, limit);
            }
        }
        taken_
    }

    /// `match()` of the form of this module. Whether the call is of it; where it is not, the
    /// flow and the plans are as they were.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the steps of one lowering, with the ghost names that its proof reads"
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn included_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, plans, start) = (flow.may(), self.plans(), *flow);
        }
        let parameters = [
            "file",
            "field",
            "column",
            "include",
            "strict",
            "mode",
            "ignoreCase",
            "nrows",
        ];
        if call.name.as_str() != "match"
            || call.stray
            || !each_once(call, &parameters)
            || !flow.cols.sorted.is_empty()
            || !flow.cols.lists.is_empty()
        {
            return false;
        }
        let Some(file_arg) = given(call, "file") else {
            return false;
        };
        let Some(file) = text_written(file_arg) else {
            return false;
        };
        if given(call, "field").is_none() || given(call, "include").is_none() {
            return false;
        }
        let Some(ignore) = super::usual_words::string_mode_written(call) else {
            return false;
        };
        proof_decl! { let ghost how = How { mode: Mode::Exact, ignore }; }
        let Some(strict) = switched(call, "strict", true) else {
            return false;
        };
        let stated = match given(call, "nrows") {
            None => false,
            Some(n) => {
                let Some(written) = text_written(n) else {
                    return false;
                };
                proof! { reveal_strlit("1"); }
                if written.as_str() != "1" {
                    return false;
                }
                true
            }
        };
        let Some(fields) = names_written(call, "field") else {
            return false;
        };
        let columns = if given(call, "column").is_some() {
            names_written(call, "column")
        } else {
            names_written(call, "field")
        };
        let Some(columns) = columns else {
            return false;
        };
        let Some(include) = names_written(call, "include") else {
            return false;
        };
        if fields.is_empty()
            || fields.len() == usize::MAX
            || columns.len() != fields.len()
            || include.is_empty()
            || include.len() == usize::MAX
        {
            return false;
        }
        if file.as_str().unicode_len() == 0
            || !all_named(&fields)
            || !all_named(&columns)
            || self.tables.contains_key(file)
            || self.defines_table(file.as_str())
        {
            return false;
        }
        proof_decl! { let ghost inc = texts_of(include@); }
        if !all_take(&include, &fields, &columns) {
            return false;
        }
        proof_decl! { let ghost input = flow.plan.formal(); }
        let main = std::mem::replace(&mut flow.plan, Plan::named(""));
        let taken_ = LookedUp {
            field: &fields,
            column: &columns,
            file: file.as_str(),
            include: &include,
            fields: &fields,
            strict,
            stated,
            ignore,
        };
        flow.plan = self.looked_nodes(call, flow, main, &taken_, at);
        proof_decl! { let ghost last = flow.plan.formal(); }

        proof_decl! { let ghost present = start.cols.kept().0; }
        self.may_keep(&include, &flow.cols);
        set_included(&mut flow.cols, &include);
        proof! {
            let (file_, field_, column_) = (file@, texts_of(fields@), texts_of(columns@));
            let shape = start.shape(query);
            let t = taking(how, field_, column_, inc, strict);
            let stage = lookup_stage(file_, t, source_at(query, call.at));
            assert(self.plans() == plans);

            assert(shape.query == query && shape.cols == start.cols.layout());
            assert(start.cols.kept().1 =~= Seq::empty());
            assert(shape.by == super::super::super::flow::ways::by_keys(Seq::empty(), false));
            assert(shape.also =~= (|g: Ground, row: Record| all_there(present, row)));
            assert(flows(input, plans, shape, was));
            assert(keyed(field_, column_));
            lemma_built(how, *self, start.cols, shape, was, present, input, last, file_, field_, column_, inc, call.at, strict);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);

            // The shape behind the stage is the flow's.
            let is = flow.shape(query);
            let made = behind_shape(shape, present, inc);
            assert(is.also =~= made.also);
            assert(is == made);
            lemma_sets_keep(start.cols.layout(), fields_to(inc));
            assert(flow.cols.layout().elements == Map::<Text, Text>::empty());
            assert(flow.cols.kept().1 == start.cols.kept().1);
            assert(super::super::super::flow::ways::all_own(flow.cols.kept().1));
            assert(flow.plan.formal() == last && flow.said@ == behind(was, stage));
            assert(flows(flow.plan.formal(), self.plans(), is, flow.said@));
            assert(flow.told(self.query@, self.plans()));
            assert(staged(*flow));

            // The stage is what the pages say of the call.
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["file"@, "field"@, "column"@, "include"@, "strict"@, "mode"@, "ignoreCase"@, "nrows"@]);
            if argument(args_of(*call), "column"@) is None {
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(columns@)));
                assert(names_given(args_of(*call), "field"@) == Some(texts_of(fields@)));
                assert(column_ == field_);
            }
            assert(!inc.contains("*"@));
            reveal_strlit("match");
            lemma_says_included(how, query, before, *call, depth, file_, field_, column_, inc, flow.cols.layout(), strict);
        }
        true
    }
}

verus! {

/// A term that is what `chosen_column` makes chooses for its column.
#[verifier::spinoff_prover]
proof fn lemma_chooses_one(
    l: Lowerer<'_>,
    cols: super::super::super::Columns,
    span: ByteSpan,
    fields: Seq<Text>,
    column: Text,
    i: int,
    more: Predicate,
    asked_: Term,
    value: Term,
)
    requires
        forall|w: World, s: Scope|
            holding(s.row, "$matches"@) is Int ==> #[trigger] crate::told::true_when(
                w,
                more,
                s,
                above(s.row, "$matches"@, 1),
            ),
        forall|q: Asked, w: World, s: Scope| #[trigger]
            l.place(cols).sees(q, w, s) ==> worth(
                w,
                asked_,
                s,
                answer(q.env, "match row"@, asked_inputs(q, span, column, fields)),
            ),
        forall|w: World, s: Scope, b: bool, y: Value|
            #![trigger crate::told::true_when(w, more, s, b), worth(w, asked_, s, y)]
            crate::told::true_when(w, more, s, b) && worth(w, asked_, s, y) ==> worth(
                w,
                value,
                s,
                if b {
                    y
                } else {
                    filled(s.row, held(i), column)
                },
            ),
        forall|w: World, s: Scope|
            holding(s.row, "$matches"@) is Missing ==> #[trigger] crate::told::true_when(
                w,
                more,
                s,
                false,
            ),
    ensures
        chooses_one(l, cols, value, span, fields, column, i),
{
    reveal(chooses_one);
    assert forall|q: Asked, w: World, here: Scope|
        #![trigger l.place(cols).sees(q, w, here)]
        l.place(cols).sees(q, w, here) && counted_or_not(here.row) implies worth(
        w,
        value,
        here,
        if above(here.row, "$matches"@, 1) {
            answer(w.env, "match row"@, asked_inputs(q, span, column, fields))
        } else {
            filled(here.row, held(i), column)
        },
    ) by {
        assert(q.env == w.env) by {
            reveal(Place::sees);
        }
        assert(counted_or_not(here.row));
        assert(crate::told::true_when(w, more, here, above(here.row, "$matches"@, 1)));
        let b = above(here.row, "$matches"@, 1);
        let y = answer(q.env, "match row"@, asked_inputs(q, span, column, fields));
        assert(crate::told::true_when(w, more, here, b));
        assert(worth(w, asked_, here, y));
    }
}

/// What the terms of all the columns give, said of each at once.
proof fn lemma_chooses_tells(
    l: Lowerer<'_>,
    cols: super::super::super::Columns,
    set: Seq<(String, Term)>,
    span: ByteSpan,
    fields: Seq<Text>,
    inc: Seq<Text>,
)
    requires
        chooses_all(l, cols, set, span, fields, inc),
    ensures
        forall|q: Asked, w: World, here: Scope, i: int|
            #![trigger l.place(cols).sees(q, w, here), set[i]]
            l.place(cols).sees(q, w, here) && counted_or_not(here.row) && 0 <= i < set.len()
                ==> worth(
                w,
                set[i].1,
                here,
                if above(here.row, "$matches"@, 1) {
                    answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
                } else {
                    filled(here.row, held(i), inc[i])
                },
            ),
{
    assert forall|q: Asked, w: World, here: Scope, i: int|
        #![trigger l.place(cols).sees(q, w, here), set[i]]
        l.place(cols).sees(q, w, here) && counted_or_not(here.row) && 0 <= i
            < set.len() implies worth(
        w,
        set[i].1,
        here,
        if above(here.row, "$matches"@, 1) {
            answer(w.env, "match row"@, asked_inputs(q, span, inc[i], fields))
        } else {
            filled(here.row, held(i), inc[i])
        },
    ) by {
        reveal(chooses_one);
        assert(chooses_one(l, cols, set[i].1, span, fields, inc[i], i));
    }
}

} // verus!
