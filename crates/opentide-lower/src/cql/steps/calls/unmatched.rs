//! `!match()` and `!matchAsArray()` over a lookup file, in their usual forms: the events
//! that no row of the file has in the columns.
//!
//! `file`, `field` and `column`, which "defaults to the field parameter", by one field or
//! several. Without `mode` and `include` a cell is compared "using exact string matching",
//! in its letter case or, with `ignoreCase=true`, in any. With `mode=cidr` the field's
//! address is in a subnet of the column, and with `mode=glob`, by one field, the column is
//! a pattern. The negated function "acts as a filter and does not perform any
//! transformation" (functions-match), so `strict` and `nrows` make no difference to it.
//! Its `include` "is disregarded". Every other form, a name that the query gives a table
//! of its own, and rows in an order of their own, are left to `negated_entry`.
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::{How, folding, mode_of};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::switch;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{columns_included, rows_given};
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
use super::included::all_named;
use crate::form::{Constant, From, Keys, Limit, Order, Plan, Predicate, Term};
use crate::placed;

#[cfg(verus_keep_ghost)]
use super::super::super::flow::Stage;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::bridge::{lemma_fit_sees, lemma_worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{closed, lemma_behind_closed, lemma_unchanged};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::drops::{drop_all, lemma_forget_flows, takes, without};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::maps::{lemma_drops, lemma_projects, says_map};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::puts::heeds;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_nodes::unchanged;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{
    May, Shape, an_order, asked, behind, event_of, fit, flows, lemma_kept_sits, only, sits,
    text_files, worth_there,
};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_all::{keys_all, param};
#[cfg(verus_keep_ghost)]
use super::super::super::keyed_test::{cell_of, keeps_unmet, unmet};
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_files;
#[cfg(verus_keep_ghost)]
use super::super::super::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Asked, Layout, args_of, argument, column_of, field};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::seen::{lemma_field_seen, one_string};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::{Include, Lookup, Mode, match_rows};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::is_box;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{names_given, of_parameters, once_each, spelled};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    defined_table, file_rows, join_not_means, looked_up, rows_tried,
};
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched::{has_meeting, lemma_unmatched, mark, marks, picks};
#[cfg(verus_keep_ghost)]
use super::super::super::unmatched_said::{had, lemma_cell, lemma_unmatched_stage, unmatched};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::included::{all_worth, keyed, keys_in, params_of};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::lookup::lemma_reference;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{is_node, lemma_apply_says, lemma_count, lemma_keep_says, lemma_order};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_pair, says, says_plan, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::rows_of;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{
    Ground, Names, ground, has_all, has_plans, lemma_node, lemma_table_of, table_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::rows::within;
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::stored;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, own, value_at};

verus! {

/// The column that marks a row found.
pub open spec fn hit() -> Text {
    "$hit"@
}

/// The row that marks a row found.
pub(super) open spec fn mark_row() -> Record {
    mark()
}

/// What the run for a row of the file gives of it.
pub(super) open spec fn row_found(marked: bool) -> Record {
    if marked {
        mark()
    } else {
        Seq::empty()
    }
}

/// What is known of a row before the lookup: that of the flow, and that it has no mark.
pub open spec fn unmarked(s: Shape) -> Shape {
    Shape {
        also: |g: Ground, row: Record| (s.also)(g, row) && value_at(row, hit()) is Missing,
        ..s
    }
}

/// What is not in the column of a field is not in the mark's.
proof fn lemma_not_the_mark(name: Text)
    ensures
        column_of(name) != hit(),
{
    reveal_strlit("$hit");
    reveal_strlit("$");
    if name.len() > 0 && name[0] == '$' {
        assert(column_of(name)[1] == name[0]);
        assert("$hit"@[1] == 'h');
    } else if name.len() > 0 {
        assert(column_of(name)[0] == name[0]);
        assert("$hit"@[0] == '$');
    } else {
        assert(column_of(name).len() != "$hit"@.len());
    }
}

/// A row that has no column under the name of the mark has no mark.
proof fn lemma_no_mark(row: Record)
    requires
        value_at(row, hit()) is Missing,
    ensures
        unmet(row),
{
    reveal_strlit("$hit");
    assert(hit().len() == 4 && hit()[1] == 'h' && hit()[2] == 'i' && hit()[3] == 't');
    reveal(opentide_semantics::value::column);
    reveal_with_fuel(opentide_semantics::value::below, 6);
    assert(opentide_semantics::value::below(Value::Map(row), hit(), 1) is Missing);
    assert(opentide_semantics::value::below(Value::Map(row), hit(), 2) is Missing);
    assert(opentide_semantics::value::below(Value::Map(row), hit(), 3) is Missing);
    assert(opentide_semantics::value::below(Value::Map(row), hit(), 4) is Missing);
}

/// The node that takes the mark away leaves the events, and the rows without one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_without_mark(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    keys: Seq<Text>,
)
    requires
        flows(input, names, s, may),
        closed(may),
        // The order heeds columns of the module's own, and not the mark.
        heeds(s.by, keys),
        forall|i: int| 0 <= i < keys.len() ==> own(#[trigger] keys[i]),
        !keys.contains(hit()),
        forall|g: Ground, a: Record, b: Record|
            #![trigger (s.also)(g, a), (s.also)(g, b)]
            (s.also)(g, a) && (forall|c: Text|
                c != hit() ==> value_at(b, c) == #[trigger] value_at(a, c)) ==> (s.also)(g, b),
        forall|p: means::Plan| #[trigger]
            says_plan(j, p) ==> says_map(
                p,
                input,
                Seq::<(String, Term)>::empty(),
                None,
                seq![hit()],
            ),
    ensures
        flows(j, names, unmarked(s), may),
{
    let mine = seq![hit()];
    let fields = Seq::<Text>::empty();
    let gone = mine;
    let does = unchanged();
    let t = unmarked(s);
    assert(takes(names, s, fields, does)) by {
        assert forall|w: World, row: Record|
            #![trigger has_plans(w, names), fit(ground(w), s, row)]
            has_plans(w, names) && fit(ground(w), s, row) implies {
            let was = event_of(ground(w), s.query, s.cols, row);
            super::super::super::flow::changes(ground(w), does, was, without(was, fields))
        } by {
            let was = event_of(ground(w), s.query, s.cols, row);
            assert(does(ground(w), was, was));
            assert(super::super::super::flow::alike(was, without(was, fields)));
        }
    }
    reveal_strlit("$hit");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    assert(hit().len() != "$time"@.len() || hit()[1] != "$time"@[1]);
    assert(own(hit()));
    assert forall|w: World, row: Record, new: Record|
        #![trigger has_plans(w, names), fit(ground(w), s, row), (t.also)(ground(w), new)]
        has_plans(w, names) && fit(ground(w), s, row) && (forall|c: Text| #[trigger]
            value_at(new, c) == if gone.contains(c) {
                Value::Missing
            } else {
                value_at(row, c)
            }) implies (t.also)(ground(w), new) by {
        assert(gone.contains(hit())) by {
            assert(gone[0] == hit());
        }
        assert forall|c: Text| c != hit() implies value_at(new, c) == #[trigger] value_at(
            row,
            c,
        ) by {
            assert(!gone.contains(c));
        }
    }
    lemma_forget_flows(j, input, gone, names, s, t.also, may, keys, fields, mine, does);
    lemma_unchanged(may, does);
    assert(drop_all(s.cols, fields) == s.cols);
}

/// The nodes of the lookup: a filter over a left `apply` of the input's rows, whose plan
/// marks a row of the file that the condition takes.
pub open spec fn looks_up(
    p: means::Plan,
    input: formal::Json,
    w: World,
    r: Predicate,
    cond: Predicate,
    file: Text,
    keys: Seq<Term>,
) -> bool {
    p matches means::Plan::Filter { input: q, condition } && {
        &&& says(r.formal(), condition)
        &&& *q matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
            &&& says_plan(input, *read)
            &&& left
            &&& max is None
            &&& params_of(params, keys)
            &&& marks(w, *plan, cond, file)
        }
    }
}

/// What a field of a row holds.
pub open spec fn field_of(name: Text) -> spec_fn(Asked) -> Value {
    |q: Asked| field(q, name)
}

/// Whether no row of the file meets the field of an event.
pub open spec fn unmet_in(h: How, file: Text, columns: Seq<Text>, fields: Seq<Text>) -> spec_fn(
    Ground,
    super::super::super::stages::Event,
) -> bool {
    |g: Ground, e: super::super::super::stages::Event|
        unmatched(h.mode, folding(h, g.env), (g.env.references)(file), columns, fields, e)
}

/// Whether a stage may keep the events that a condition holds of.
pub open spec fn gives_filtered(
    stage: Stage,
    g: Ground,
    before: super::super::super::stages::Events,
    holds: spec_fn(Ground, super::super::super::stages::Event) -> bool,
) -> bool {
    stage(g, before, before.filter(|e: super::super::super::stages::Event| holds(g, e)))
}

/// The filter keeps the events that no row of the file meets.
#[verifier::spinoff_prover]
proof fn lemma_unmatched_flows(
    h: How,
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: May,
    stage: Stage,
    r: Predicate,
    cond: Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    keys: Seq<Term>,
)
    requires
        flows(input, names, s, may),
        an_order(s.by),
        t.query == s.query,
        t.cols == s.cols,
        t.by == s.by,
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> (t.also)(g, row),
        forall|g: Ground, row: Record| #[trigger]
            (s.also)(g, row) ==> value_at(row, hit()) is Missing,
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> looks_up(
                p,
                input,
                w,
                r,
                cond,
                file,
                keys,
            ),
        keeps_unmet(r),
        keys_all(h, cond, columns),
        keyed(fields, columns),
        all_worth(names, s.query, s.cols, keys, fields),
        forall|g: Ground, before: super::super::super::stages::Events|
            (names.given)(g) ==> #[trigger] gives_filtered(
                stage,
                g,
                before,
                unmet_in(h, file, columns, fields),
            ),
    ensures
        flows(j, names, t, behind(may, stage)),
{
    let last = |g: Ground, rows: Table| sits(g, t, behind(may, stage), rows);
    let first = |g: Ground, rows: Table| sits(g, s, may, rows);
    assert forall|w: World, p: means::Plan, at: Scope|
        has_plans(w, names) && #[trigger] says_plan(j, p) implies (#[trigger] table(
        w,
        p,
        at,
    ) matches Ok(rows) && last(ground(w), rows)) by {
        let g = ground(w);
        assert((names.given)(g));
        assert(looks_up(p, input, w, r, cond, file, keys));
        let apply = *p->Filter_input;
        let read = *apply->Apply_input;
        let params = apply->Apply_params;
        lemma_table_of(w, input, read, at.part(0).part(0), names, first);
        let rows = table(w, read, at.part(0).part(0))->Ok_0;
        let of = |row: Record| keys_in(g, s.query, s.cols, fields, row);
        let good = |row: Record| fit(g, s, row);
        assert forall|row: Record| #[trigger] good(row) implies unmet(row) && of(row).len()
            == columns.len() && (forall|k: int|
            0 <= k < columns.len() ==> one_string(#[trigger] of(row)[k])) by {
            lemma_no_mark(row);
            let here = Scope { row, ..at };
            lemma_fit_sees(w, names, s, row, here);
            assert forall|k: int| 0 <= k < columns.len() implies one_string(
                #[trigger] of(row)[k],
            ) by {
                assert(fields[k].len() > 0);
                lemma_field_seen(
                    super::super::super::seen::Place { query: s.query, cols: s.cols },
                    asked(g, s.query, s.cols, row),
                    w,
                    here,
                    fields[k],
                );
            }
        }
        assert forall|here: Scope| #[trigger]
            within(here, at.part(0)) && good(here.row) implies forall|i: int|
            0 <= i < params.len() ==> #[trigger] gives(w, params[i].1, here, of(here.row)[i]) by {
            assert(super::super::super::flow::sound(g, s.query, s.cols, here.row));
            assert forall|i: int| 0 <= i < params.len() implies #[trigger] gives(
                w,
                params[i].1,
                here,
                of(here.row)[i],
            ) by {
                assert(worth_there(names, s.query, s.cols, keys[i], field_of(fields[i])));
                let says = field_of(fields[i]);
                assert(worth(w, keys[i], here, says(asked(g, s.query, s.cols, here.row))));
                assert(says_term(keys[i].formal(), params[i].1));
            }
        }
        let file_of = rows_of(w, file);
        assert forall|i: int, k: int|
            0 <= i < file_of.len() && 0 <= k < columns.len() implies one_string(
            cell_of(#[trigger] file_of[i], #[trigger] columns[k]),
        ) by {
            let held = (g.env.references)(file)[i];
            assert(file_of[i] == stored(held));
            assert forall|n: Text| one_string(#[trigger] value_at(stored(held), n)) by {
                reveal(super::super::super::flow::text_files);
                assert(super::super::super::flow::a_text(value_at(stored(held), n)));
            }
            lemma_cell(held, columns[k]);
        }
        assert forall|i: int| 0 <= i < rows.len() implies good((#[trigger] rows[i]).row) by {
            assert(fit(g, s, rows[i].row));
        }
        lemma_unmatched(h, w, p, at, r, cond, columns, file, of, good);
        let holds = unmet_in(h, file, columns, fields);
        assert forall|before: super::super::super::stages::Events| #[trigger]
            gives_filtered(stage, g, before, holds) by {
            assert(gives_filtered(stage, g, before, unmet_in(h, file, columns, fields)));
        }
        let passes = |row: Record| holds(g, event_of(g, s.query, s.cols, row));
        let other = |row: Record|
            !has_meeting(h.mode, folding(h, w.env), file_of, columns, of(row));
        assert(file_of =~= (g.env.references)(file).map_values(|row: Record| stored(row)));
        assert forall|row: Record| #[trigger] passes(row) == other(row) by {
            assert(had(fields, event_of(g, s.query, s.cols, row)) =~= of(row));
        }
        assert(passes =~= other);
        lemma_kept_sits(g, s, may, rows, holds);
        let out = crate::told::kept(rows, passes);
        lemma_as_stage(g, s, t, may, out, holds, stage);
    }
    reveal(table_of);
}

/// A table that sits behind the filter sits behind the stage, in the wider shape.
pub(super) proof fn lemma_as_stage(
    g: Ground,
    s: Shape,
    t: Shape,
    may: May,
    rows: Table,
    holds: spec_fn(Ground, super::super::super::stages::Event) -> bool,
    stage: Stage,
)
    requires
        sits(g, s, behind(may, only(holds)), rows),
        t.query == s.query,
        t.cols == s.cols,
        t.by == s.by,
        forall|g: Ground, row: Record| #[trigger] (s.also)(g, row) ==> (t.also)(g, row),
        forall|before: super::super::super::stages::Events| #[trigger]
            gives_filtered(stage, g, before, holds),
    ensures
        sits(g, t, behind(may, stage), rows),
{
    assert forall|i: int| 0 <= i < rows.len() implies fit(g, t, (#[trigger] rows[i]).row) by {
        assert(fit(g, s, rows[i].row));
    }
    let was = choose|order: Seq<int>| #[trigger]
        super::super::super::flow::in_turn(g, s.by, rows, order);
    assert(super::super::super::flow::in_turn(g, t.by, rows, was));
    assert forall|order: Seq<int>| #[trigger]
        super::super::super::flow::in_turn(g, t.by, rows, order) implies behind(may, stage)(
        g,
        super::super::super::flow::arranged(super::super::super::flow::events(g, t, rows), order),
    ) by {
        assert(super::super::super::flow::in_turn(g, s.by, rows, order));
        let after = super::super::super::flow::arranged(
            super::super::super::flow::events(g, s, rows),
            order,
        );
        assert(super::super::super::flow::events(g, t, rows) =~= super::super::super::flow::events(
            g,
            s,
            rows,
        ));
        let (before, made) = choose|
            before: super::super::super::stages::Events,
            made: super::super::super::stages::Events,
        | #[trigger]
            may(g, before) && #[trigger] only(holds)(g, before, made)
                && super::super::super::flow::all_alike(made, after);
        assert(gives_filtered(stage, g, before, holds));
    }
}

/// The fields that every row has are there in a row that differs in the mark alone.
pub(super) proof fn lemma_still_present(present: Set<Text>, a: Record, b: Record)
    requires
        super::super::super::all_there(present, a),
        forall|c: Text| c != hit() ==> value_at(b, c) == #[trigger] value_at(a, c),
    ensures
        super::super::super::all_there(present, b),
{
    assert forall|name: Text| #[trigger] present.contains(name) implies !(value_at(
        b,
        column_of(name),
    ) is Missing) by {
        lemma_not_the_mark(name);
        assert(value_at(b, column_of(name)) == value_at(a, column_of(name)));
    }
}

/// A filter over an `apply` of the input, whose plan marks a row, looks the rows up.
proof fn lemma_look_up(
    last: formal::Json,
    input: formal::Json,
    marked: formal::Json,
    names: Names,
    r: Predicate,
    cond: Predicate,
    file: Text,
    keys: Seq<Term>,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Filter { input: q, condition } && says(
                r.formal(),
                condition,
            ) && (*q matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
                &&& says_plan(input, *read)
                &&& left
                &&& max is None
                &&& params_of(params, keys)
                &&& says_plan(marked, *plan)
            })),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(marked, p) ==> #[trigger] picks(w, p, cond, file, mark()),
    ensures
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_up(
                p,
                input,
                w,
                r,
                cond,
                file,
                keys,
            ),
{
    assert forall|w: World, p: means::Plan| #[trigger]
        says_plan(last, p) && #[trigger] has_plans(w, names) implies looks_up(
        p,
        input,
        w,
        r,
        cond,
        file,
        keys,
    ) by {
        let q = *p->Filter_input;
        let plan = *q->Apply_plan;
        assert(says_plan(marked, plan));
        assert(picks(w, plan, cond, file, mark()));
    }
}

/// What `kept_unmarked` says of the `apply`, said of the keys.
proof fn lemma_marks_said(
    last: formal::Json,
    input: formal::Json,
    marked: formal::Json,
    r: Predicate,
    keys: Seq<Term>,
    params: Seq<(String, Term)>,
)
    requires
        keys.len() == params.len(),
        forall|i: int|
            0 <= i < keys.len() ==> (#[trigger] params[i]).0@ == param(i) && params[i].1 == keys[i],
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Filter { input: q, condition } && says(
                r.formal(),
                condition,
            ) && (*q matches means::Plan::Apply { input: read, params: said, plan, left, max, .. }
                && {
                &&& says_plan(input, *read)
                &&& left
                &&& max is None
                &&& said.len() == params.len()
                &&& forall|i: int|
                    0 <= i < said.len() ==> (#[trigger] said[i]).0 == params[i].0@ && says_term(
                        params[i].1.formal(),
                        said[i].1,
                    )
                &&& says_plan(marked, *plan)
            })),
    ensures
        forall|p: means::Plan| #[trigger]
            says_plan(last, p) ==> (p matches means::Plan::Filter { input: q, condition } && says(
                r.formal(),
                condition,
            ) && (*q matches means::Plan::Apply { input: read, params: said, plan, left, max, .. }
                && {
                &&& says_plan(input, *read)
                &&& left
                &&& max is None
                &&& params_of(said, keys)
                &&& says_plan(marked, *plan)
            })),
{
    assert forall|p: means::Plan| #[trigger] says_plan(last, p) implies (
    p matches means::Plan::Filter { input: q, condition } && says(r.formal(), condition) && (
    *q matches means::Plan::Apply { input: read, params: said, plan, left, max, .. } && {
        &&& says_plan(input, *read)
        &&& left
        &&& max is None
        &&& params_of(said, keys)
        &&& says_plan(marked, *plan)
    })) by {
        if let means::Plan::Filter { input: q, .. } = p {
            if let means::Plan::Apply { params: said, .. } = *q {
                assert forall|i: int| 0 <= i < keys.len() implies (#[trigger] said[i]).0 == param(i)
                    && says_term(keys[i].formal(), said[i].1) by {
                    assert(said[i].0 == params[i].0@);
                    assert(params[i].1 == keys[i]);
                }
            }
        }
    }
}

/// The nodes of the step give the events that no row of the file meets.
#[verifier::spinoff_prover]
proof fn lemma_lookup(
    h: How,
    strict: bool,
    nrows: nat,
    include: Include,
    last: formal::Json,
    main: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    r: Predicate,
    cond: Predicate,
    file: Text,
    columns: Seq<Text>,
    fields: Seq<Text>,
    keys: Seq<Term>,
    ways: Seq<super::super::super::flow::ways::Way>,
)
    requires
        flows(main, names, s, may),
        closed(may),
        // The order is that of columns of the module's own, none of them the mark.
        s.by == super::super::super::flow::ways::by_keys(ways, false),
        super::super::super::flow::ways::all_own(ways),
        !super::super::super::flow::ways::columns(ways).contains(hit()),
        forall|g: Ground, a: Record, b: Record|
            #![trigger (s.also)(g, a), (s.also)(g, b)]
            (s.also)(g, a) && (forall|c: Text|
                c != hit() ==> value_at(b, c) == #[trigger] value_at(a, c)) ==> (s.also)(g, b),
        forall|p: means::Plan| #[trigger]
            says_plan(input, p) ==> says_map(
                p,
                main,
                Seq::<(String, Term)>::empty(),
                None,
                seq![hit()],
            ),
        forall|g: Ground| #[trigger]
            (names.given)(g) ==> super::super::super::flow::vendors(g) && text_files(g),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(last, p) && #[trigger] has_plans(w, names) ==> looks_up(
                p,
                input,
                w,
                r,
                cond,
                file,
                keys,
            ),
        keeps_unmet(r),
        keys_all(h, cond, columns),
        h.mode is Glob ==> fields.len() == 1,
        keyed(fields, columns),
        all_worth(names, s.query, s.cols, keys, fields),
    ensures
        flows(
            last,
            names,
            s,
            behind(
                may,
                looked_up(
                    file_rows(file),
                    usual(h, fields, columns, strict, nrows, include),
                    false,
                    "_now"@,
                    true,
                ),
            ),
        ),
{
    let stage = looked_up(
        file_rows(file),
        usual(h, fields, columns, strict, nrows, include),
        false,
        "_now"@,
        true,
    );
    let mid = unmarked(s);
    assert(an_order(mid.by)) by {
        super::super::super::flow::ways::lemma_by_keys(ways, false);
        assert(mid.by == s.by);
    }
    let ordered = super::super::super::flow::ways::columns(ways);
    assert(heeds(s.by, ordered)) by {
        super::super::super::flow::ways::lemma_by_keys(ways, false);
    }
    assert forall|i: int| 0 <= i < ordered.len() implies own(#[trigger] ordered[i]) by {
        assert(ordered[i] == ways[i].0);
        assert(super::super::super::flow::ways::plain_column(ways[i].0));
    }
    lemma_without_mark(input, main, names, s, may, ordered);
    assert forall|g: Ground, events: super::super::super::stages::Events|
        (names.given)(g) implies #[trigger] gives_filtered(
        stage,
        g,
        events,
        unmet_in(h, file, columns, fields),
    ) by {
        assert(text_files(g));
        assert forall|i: int, n: Text| 0 <= i < (g.env.references)(file).len() implies one_string(
            #[trigger] value_at(stored(#[trigger] (g.env.references)(file)[i]), n),
        ) by {
            reveal(super::super::super::flow::text_files);
            assert(super::super::super::flow::a_text(
                value_at(stored((g.env.references)(file)[i]), n),
            ));
        }
        lemma_unmatched_stage(
            h,
            g,
            events,
            file,
            usual(h, fields, columns, strict, nrows, include),
            fields,
            columns,
            "_now"@,
        );
        let one = |e: super::super::super::stages::Event| unmet_in(h, file, columns, fields)(g, e);
        let two = |e: super::super::super::stages::Event|
            unmatched(h.mode, folding(h, g.env), (g.env.references)(file), columns, fields, e);
        assert(one =~= two);
    }
    lemma_unmatched_flows(
        h,
        last,
        input,
        names,
        mid,
        s,
        may,
        stage,
        r,
        cond,
        file,
        columns,
        fields,
        keys,
    );
}

/// What the pages say of a `!match()` of this form.
#[verifier::spinoff_prover]
proof fn lemma_says_unmatched(
    h: How,
    strict: bool,
    nrows: nat,
    include: Include,
    array: bool,
    query: Text,
    before: Layout,
    call: Call,
    depth: nat,
    file: Text,
    fields: Seq<Text>,
    columns: Seq<Text>,
    after: Layout,
)
    requires
        h.mode is Glob ==> fields.len() == 1,
        call.name@ == if array {
            "matchAsArray"@
        } else {
            "match"@
        },
        array ==> h.mode is Exact && argument(args_of(call), "mode"@) is None,
        rows_given(args_of(call), array) == Some(nrows),
        columns_included(args_of(call)) == Some(include),
        !call.stray,
        of_parameters(args_of(call), unmatched_parameters()),
        once_each(args_of(call)),
        argument(args_of(call), "file"@) matches Some(a) && spelled(a) == Some(file),
        names_given(args_of(call), "field"@) == Some(fields),
        if argument(args_of(call), "column"@) is Some {
            names_given(args_of(call), "column"@) == Some(columns)
        } else {
            columns == fields
        },
        keyed(fields, columns),
        file.len() > 0,
        defined_table(query, file) is None,
        super::usual_words::mode_said(args_of(call), h.mode),
        switch(args_of(call), "ignoreCase"@, false) == Some(h.ignore),
        switch(args_of(call), "strict"@, true) == Some(strict),
    ensures
        join_not_means(
            query,
            before,
            call,
            depth,
            looked_up(
                file_rows(file),
                usual(h, fields, columns, strict, nrows, include),
                false,
                "_now"@,
                true,
            ),
            after,
        ),
{
    reveal(super::usual_words::mode_said);
    reveal(super::usual_words::string_mode);
    let args = args_of(call);
    let three = unmatched_parameters();
    reveal_strlit("file");
    reveal_strlit("field");
    reveal_strlit("column");
    reveal_strlit("table");
    reveal_strlit("mode");
    reveal_strlit("string");
    reveal_strlit("cidr");
    reveal_strlit("glob");
    assert("glob"@ != "string"@) by {
        assert("glob"@.len() != "string"@.len());
    }
    assert("glob"@ != "cidr"@) by {
        assert("glob"@[0] != "cidr"@[0]);
    }
    assert("cidr"@ != "string"@) by {
        assert("cidr"@.len() != "string"@.len());
    }
    reveal_strlit("glob");
    reveal_strlit("ignoreCase");
    reveal_strlit("include");
    reveal_strlit("nrows");
    reveal_strlit("matchAsArray");
    reveal_strlit("max");
    reveal_strlit("strict");
    reveal_strlit("asArray");
    reveal_strlit("join");
    reveal_strlit("match");
    reveal_strlit("selfJoinFilter");
    assert("match"@ != "join"@) by {
        assert("match"@.len() != "join"@.len());
    }
    assert("match"@ != "selfJoinFilter"@) by {
        assert("match"@.len() != "selfJoinFilter"@.len());
    }
    let others = seq!["table"@, "glob"@, "asArray"@];
    assert forall|k: int| 0 <= k < others.len() implies argument(
        args,
        #[trigger] others[k],
    ) is None by {
        assert(!three.contains(others[k])) by {
            assert forall|i: int| 0 <= i < three.len() implies three[i] != others[k] by {
                assert(three[i].len() != others[k].len() || three[i][0] != others[k][0]);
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
        assert(three.contains(args[k].0));
        let j = choose|j: int| 0 <= j < three.len() && three[j] == args[k].0;
        assert(parameters[2] == three[0] && parameters[1] == three[1] && parameters[0] == three[2]
            && parameters[7] == three[3] && parameters[5] == three[4] && parameters[9] == three[5]
            && parameters[8] == three[6] && parameters[6] == three[7]);
    }
    assert(of_parameters(args, parameters));
    if array {
        // The parameters of `matchAsArray()`, which has no `mode`.
        let listed = seq![
            "asArray"@,
            "column"@,
            "field"@,
            "file"@,
            "table"@,
            "ignoreCase"@,
            "include"@,
            "nrows"@,
            "strict"@,
        ];
        assert forall|k: int| 0 <= k < args.len() implies listed.contains(
            (#[trigger] args[k]).0,
        ) by {
            assert(three.contains(args[k].0));
            let j = choose|j: int| 0 <= j < three.len() && three[j] == args[k].0;
            if j == 3 {
                lemma_not_absent(args, "mode"@, k);
            }
            assert(listed[3] == three[0] && listed[2] == three[1] && listed[1] == three[2]
                && listed[5] == three[4] && listed[8] == three[5] && listed[7] == three[6]
                && listed[6] == three[7]);
        }
        assert(of_parameters(args, listed));
        assert("matchAsArray"@ != "join"@) by {
            assert("matchAsArray"@.len() != "join"@.len());
        }
        assert("matchAsArray"@ != "selfJoinFilter"@) by {
            assert("matchAsArray"@.len() != "selfJoinFilter"@.len());
        }
        assert("matchAsArray"@ != "match"@) by {
            assert("matchAsArray"@.len() != "match"@.len());
        }
    }
    let rows = file_rows(file);
    assert(rows_tried(rows));
    // A negated lookup is the same stage whether or not it would build an array.
    let t = usual(h, fields, columns, strict, nrows, include);
    assert(looked_up(rows, t, array, "_now"@, true) =~= looked_up(rows, t, false, "_now"@, true));
    reveal_with_fuel(super::super::super::stages::read::joins::match_says, 2);
    reveal_with_fuel(super::super::super::stages::read::joins::named_rows, 2);
}

/// An argument that is there is one the call has.
proof fn lemma_not_absent(args: Seq<(Text, Arg)>, name: Text, k: int)
    requires
        argument(args, name) is None,
        0 <= k < args.len(),
        args[k].0 == name,
    ensures
        false,
    decreases args.len(),
{
    if k > 0 && args[0].0 != name {
        assert(args.skip(1)[k - 1] == args[k]);
        lemma_not_absent(args.skip(1), name, k - 1);
    }
}

/// The lookup of the usual form.
pub open spec fn usual(
    h: How,
    fields: Seq<Text>,
    columns: Seq<Text>,
    strict: bool,
    nrows: nat,
    include: Include,
) -> Lookup {
    Lookup {
        fields: fields,
        columns: columns,
        mode: h.mode,
        ignore_case: h.ignore,
        include: include,
        nrows: nrows,
        strict: strict,
    }
}

/// The parameters of the calls of this form.
spec fn unmatched_parameters() -> Seq<Text> {
    seq!["file"@, "field"@, "column"@, "mode"@, "ignoreCase"@, "strict"@, "nrows"@, "include"@]
}

/// Where no argument is of a parameter, it has none.
proof fn lemma_not_written(args: Seq<(Text, Arg)>, name: Text)
    requires
        of_parameters(args, unmatched_parameters()),
        !unmatched_parameters().contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        let rest = args.skip(1);
        assert(unmatched_parameters().contains(args[0].0));
        assert forall|i: int| 0 <= i < rest.len() implies unmatched_parameters().contains(
            (#[trigger] rest[i]).0,
        ) by {
            assert(rest[i] == args[i + 1]);
        }
        lemma_not_written(rest, name);
    }
}

/// Whether these are the columns that give the row `found`: the mark, or nothing.
pub(super) open spec fn sets_said(set: Seq<(String, Term)>, found: Record) -> bool {
    if found == mark() {
        set.len() == 1 && set[0].0@ == hit() && forall|x: means::Term| #[trigger]
            says_term(set[0].1.formal(), x) ==> x == means::Term::Const(Value::Bool(true))
    } else {
        found == Seq::<(Text, Value)>::empty() && set.len() == 0
    }
}

/// The plan that gives `found` for a row of the reference `file` that the test takes.
proof fn lemma_picks(
    w: World,
    p: means::Plan,
    j_ref: formal::Json,
    b_ref: formal::Json,
    columns: Seq<String>,
    file: Text,
    cond: Predicate,
    j_filter: formal::Json,
    b_filter: formal::Json,
    j_keep: formal::Json,
    b_keep: formal::Json,
    order: Order,
    b_map: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
    found: Record,
)
    requires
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
        order.0@.len() == 0,
        is_node(
            b_keep,
            "keep"@,
            seq![
                ("input"@, j_filter),
                ("n"@, crate::made::nodes::by_whom(1u32.formal(), From::Default)),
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
        sets_said(set, found),
        keep.len() == 0,
    ensures
        picks(w, p, cond, file, found),
{
    lemma_projects(b_map, j_keep, set, keep, p);
    assert(keep.map_values(|n: String| n@) =~= Seq::<Text>::empty());
    let kept_plan = *p->Map_input;
    assert(says_plan(b_keep, kept_plan));
    lemma_first_row(b_keep, j_filter, order, kept_plan);
    let filtered = *kept_plan->Keep_input;
    let reference = *filtered->Filter_input;
    assert(says_plan(b_ref, reference));
    lemma_reference(b_ref, file, each(columns), reference);
}

/// A `keep` of one row of all, without an order.
pub(super) proof fn lemma_first_row(
    b: formal::Json,
    input: formal::Json,
    order: Order,
    p: means::Plan,
)
    requires
        says_plan(b, p),
        order.0@.len() == 0,
        is_node(
            b,
            "keep"@,
            seq![
                ("input"@, input),
                ("n"@, crate::made::nodes::by_whom(1u32.formal(), From::Default)),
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
        ("n"@, crate::made::nodes::by_whom(1u32.formal(), From::Default)),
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

} // verus!
/// The number that `nrows` asks for: "max" is 500, `matchAsArray()` has to be given one,
/// up to 10, and `match()` has 1 without it.
#[verus_spec(r =>
    ensures
        r matches Some(n) ==> rows_given(args_of(*call), array) == Some(n as nat),
)]
fn rows_written(call: &Call, array: bool) -> Option<u32> {
    let Some(arg) = given(call, "nrows") else {
        return if array { None } else { Some(1) };
    };
    let text = text_written(arg)?;
    proof! { reveal_strlit("max"); }
    if !array && text.as_str() == "max" {
        return Some(500);
    }
    let most = if array { 10 } else { 500 };
    let (_, n) = super::joined_args::number_written(call, "nrows", 1, most)?;
    Some(n)
}

/// What a negated lookup of this module says: whether it is `matchAsArray()`, its mode and
/// folding, how many rows, the file, the fields, the columns and those of `include`.
type Negated<'a> = (
    bool,
    (bool, bool, bool),
    u32,
    &'a String,
    Vec<String>,
    Vec<String>,
    Vec<String>,
);

/// Whether each name is a column's: none is `*`, and none begins as a name of the
/// module's own.
#[verus_spec(r =>
    ensures
        r ==> !texts_of(names@).contains("*"@),
)]
fn all_columns_named(names: &[String]) -> bool {
    let mut i = 0;
    proof! { reveal_strlit("*"); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            "*"@ == seq!['*'],
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@ != "*"@,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        if name.unicode_len() == 0 {
            return false;
        }
        let first = name.get_char(0);
        if first == '*' || first == '$' {
            return false;
        }
        i += 1;
    }
    proof! {
        assert forall|k: int| 0 <= k < texts_of(names@).len() implies #[trigger] texts_of(names@)[k]
            != "*"@ by {
            assert(names@[k]@ != "*"@);
        }
    }
    true
}

/// The columns a lookup reads: those of the key, and those that `include` names.
#[verus_verify]
fn also_read(columns: &[String], include: &[String]) -> Vec<String> {
    let mut read: Vec<String> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        read.push(columns[i].clone());
        i += 1;
    }
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            j <= include@.len(),
        decreases include@.len() - j,
    ))]
    while j < include.len() {
        let mut held = false;
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= read@.len(),
                j < include@.len(),
            decreases read@.len() - k,
        ))]
        while k < read.len() {
            if read[k] == include[j] {
                held = true;
            }
            k += 1;
        }
        if !held {
            read.push(include[j].clone());
        }
        j += 1;
    }
    read
}

/// The words of a `!match()` or a `!matchAsArray()` of the form of this module.
#[verus_spec(r =>
    ensures
        r matches Some((array, (cidr, glob, ignore), rows, file, fields, columns, _include)) ==> {
            &&& columns_included(args_of(*call)) is Some
            &&& call.name@ == if array { "matchAsArray"@ } else { "match"@ }
            &&& array ==> mode_of(cidr, glob) is Exact && argument(args_of(*call), "mode"@) is None
            &&& glob ==> fields@.len() == 1
            &&& rows_given(args_of(*call), array) == Some(rows as nat)
            &&& !call.stray
            &&& of_parameters(args_of(*call), unmatched_parameters())
            &&& once_each(args_of(*call))
            &&& argument(args_of(*call), "file"@) matches Some(a) && spelled(a) == Some(file@)
            &&& names_given(args_of(*call), "field"@) == Some(texts_of(fields@))
            &&& if argument(args_of(*call), "column"@) is Some {
                names_given(args_of(*call), "column"@) == Some(texts_of(columns@))
            } else {
                texts_of(columns@) == texts_of(fields@)
            }
            &&& fields@.len() == columns@.len() > 0
            &&& super::usual_words::mode_said(args_of(*call), mode_of(cidr, glob))
            &&& switch(args_of(*call), "ignoreCase"@, false) == Some(ignore)
            &&& switch(args_of(*call), "strict"@, true) is Some
        },
)]
#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
fn negated_asked(call: &Call) -> Option<Negated<'_>> {
    let parameters = [
        "file",
        "field",
        "column",
        "mode",
        "ignoreCase",
        "strict",
        "nrows",
        "include",
    ];
    // A negated `matchAsArray()` adds nothing, so it is the `!match()` of the same words.
    let array = call.name.as_str() == "matchAsArray";
    if (!array && call.name.as_str() != "match") || call.stray || !each_once(call, &parameters) {
        return None;
    }
    let (cidr, glob, ignore) = super::usual_words::mode_written(call)?;
    // `matchAsArray()` has no `mode`.
    if array && given(call, "mode").is_some() {
        return None;
    }
    // Which rows and how many make no difference to an event that none is for.
    let rows = rows_written(call, array)?;
    // `!match()` keeps the events without a row whatever `strict` says.
    switched(call, "strict", true)?;
    let file_arg = given(call, "file")?;
    let file = text_written(file_arg)?;
    given(call, "field")?;
    let fields = names_written(call, "field")?;
    let columns = if given(call, "column").is_some() {
        names_written(call, "column")?
    } else {
        names_written(call, "field")?
    };
    // "mode=glob does not support multi-column matching" (functions-match).
    if fields.is_empty() || columns.len() != fields.len() || (glob && fields.len() != 1) {
        return None;
    }
    // A negated lookup "disregards" `include`, whatever columns it names.
    let include = if given(call, "include").is_some() {
        names_written(call, "include")?
    } else {
        Vec::new()
    };
    if !all_columns_named(&include) {
        return None;
    }
    proof! {
        reveal(super::usual_words::mode_said);
        reveal_strlit("match");
        reveal_strlit("matchAsArray");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["file"@, "field"@, "column"@, "mode"@, "ignoreCase"@, "strict"@, "nrows"@, "include"@]);
        if argument(args_of(*call), "column"@) is None {
            assert(names_given(args_of(*call), "field"@) == Some(texts_of(columns@)));
            assert(names_given(args_of(*call), "field"@) == Some(texts_of(fields@)));
        }
    }
    Some((
        array,
        (cidr, glob, ignore),
        rows,
        file,
        fields,
        columns,
        include,
    ))
}

#[verus_verify]
impl Lowerer<'_> {
    /// The rows without a column under the name of the mark.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> says_map(
                p,
                of.formal(),
                Seq::<(String, Term)>::empty(),
                None,
                seq![hit()],
            ),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn without_mark(&self, of: Plan, at: ByteSpan) -> Plan {
        proof_decl! { let ghost from = of.formal(); }
        let gone: Vec<String> = vec!["$hit".to_owned()];
        proof_decl! { let ghost dropped = gone@; }
        let node = of.without(gone);
        proof_decl! { let ghost b_node = node.formal(); }
        let node = placed::plan(&self.s, node, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(node.formal(), p) implies says_map(
                p,
                from,
                Seq::<(String, Term)>::empty(),
                None,
                seq![hit()],
            ) by {
                assert(says_plan(b_node, p));
                lemma_drops(b_node, from, dropped, p);
                assert(dropped.map_values(|n: String| n@) =~= seq![hit()]);
            }
        }
        node
    }

    /// The plan that takes one of the rows of the file that the test takes, and marks it
    /// where it is asked to.
    #[verus_spec(r =>
        ensures
            forall|w: World, p: means::Plan| #[trigger]
                says_plan(r.formal(), p) ==> #[trigger] picks(w, p, test, file@, row_found(marked)),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn one_row_of(
        &self,
        file: &str,
        columns: &[String],
        test: Predicate,
        marked: bool,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost cond = test; }
        let mut held: Vec<String> = Vec::new();
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= columns@.len(),
            decreases columns@.len() - c,
        ))]
        while c < columns.len() {
            held.push(columns[c].clone());
            c += 1;
        }
        proof_decl! { let ghost held_columns = held@; }
        let rows = Plan::reference(file, held);
        proof_decl! { let ghost b_ref = rows.formal(); }
        let rows = placed::plan(&self.s, rows, at);
        proof_decl! { let ghost j_ref = rows.formal(); }

        let met = rows.filter(test);
        proof_decl! { let ghost b_filter = met.formal(); }
        let met = placed::plan(&self.s, met, at);
        proof_decl! { let ghost j_filter = met.formal(); }

        let order = Order(Vec::new());
        proof_decl! { let ghost no_keys = order; }
        let first = met.keep(Limit::by(From::Default, 1), Keys::None, order);
        proof_decl! { let ghost b_keep = first.formal(); }
        proof! {
            let from = j_filter;
            assert(seq![("input"@, from), ("n"@, crate::made::nodes::by_whom(1u32.formal(), From::Default)), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::<(Seq<char>, formal::Json)>::empty() + seq![("order"@, no_keys.formal())] =~= seq![
                ("input"@, from),
                ("n"@, crate::made::nodes::by_whom(1u32.formal(), From::Default)),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, no_keys.formal()),
            ]);
        }
        let first = placed::plan(&self.s, first, at);
        proof_decl! { let ghost j_keep = first.formal(); }

        let mut set: Vec<(String, Term)> = Vec::new();
        if marked {
            let made = Term::constant(Constant::Bool(true));
            let yes = placed::term(&self.s, made, at);
            set.push(("$hit".to_owned(), yes));
        }
        proof_decl! { let ghost set_said = set@; }
        let none: Vec<String> = Vec::new();
        proof_decl! { let ghost none_said = none@; }
        let mark = first.project(set, none);
        proof_decl! { let ghost b_map = mark.formal(); }
        let mark = placed::plan(&self.s, mark, at);
        proof! {
            assert(sets_said(set_said, row_found(marked))) by {
                if marked {
                    assert(mark_row()[0].0 == hit());
                } else {
                    assert(row_found(marked).len() != mark_row().len());
                }
            }
            assert forall|w: World, p: means::Plan| #[trigger]
                says_plan(mark.formal(), p) implies #[trigger] picks(w, p, cond, file@, row_found(marked)) by {
                assert(says_plan(b_map, p));
                lemma_picks(w, p, j_ref, b_ref, held_columns, file@, cond, j_filter, b_filter, j_keep, b_keep, no_keys, b_map, set_said, none_said, row_found(marked));
            }
        }
        mark
    }

    /// The input's rows behind the lookup, without those that a row was found for.
    #[verus_spec(r =>
        ensures
            forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> (
                p matches means::Plan::Filter { input, condition } && says(not.formal(), condition)
                && (*input matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
                    &&& says_plan(main.formal(), *read)
                    &&& left
                    &&& max is None
                    &&& params.len() == keys@.len()
                    &&& forall|i: int|
                        0 <= i < params.len() ==> (#[trigger] params[i]).0 == keys@[i].0@
                            && says_term(keys@[i].1.formal(), params[i].1)
                    &&& says_plan(mark.formal(), *plan)
                })),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn kept_unmarked(
        &self,
        main: Plan,
        keys: Vec<(String, Term)>,
        mark: Plan,
        not: Predicate,
        at: ByteSpan,
    ) -> Plan {
        proof_decl! { let ghost (from, marked, params_said, none_found) = (main.formal(), mark.formal(), keys@, not); }
        let applied = self.kept_keys(main, keys, mark, false, at);
        proof_decl! { let ghost j_apply = applied.formal(); }
        let kept = applied.filter(not);
        proof_decl! { let ghost b_kept = kept.formal(); }
        let kept = placed::plan(&self.s, kept, at);
        proof! {
            assert forall|p: means::Plan| #[trigger] says_plan(kept.formal(), p) implies (
            p matches means::Plan::Filter { input, condition } && says(none_found.formal(), condition)
                && (*input matches means::Plan::Apply { input: read, params, plan, left, max, .. } && {
                &&& says_plan(from, *read)
                &&& left
                &&& max is None
                &&& params.len() == params_said.len()
                &&& forall|i: int|
                    0 <= i < params.len() ==> (#[trigger] params[i]).0 == params_said[i].0@
                        && says_term(params_said[i].1.formal(), params[i].1)
                &&& says_plan(marked, *plan)
            })) by {
                assert(says_plan(b_kept, p));
                let q = *p->Filter_input;
                assert(says_plan(j_apply, q));
            }
        }
        kept
    }

    /// `!match()` of the form of this module. Whether the call is of it; where it is not, the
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
            r ==> super::super::super::stages::read::calls::negates_join(call.name@)
                && final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    (join_not_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout()) || is_box(s))
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    pub(super) fn unmatched_step(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
        written: ByteSpan,
    ) -> bool {
        proof_decl! {
            let ghost (query, depth, before) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, plans, start) = (flow.may(), self.plans(), *flow);
        }
        let Some((_array, (cidr, glob, ignore), _rows, file, fields, columns, include)) =
            negated_asked(call)
        else {
            return false;
        };
        // The nodes of the step must not write what the rows are ordered by.
        if flow.cols.sorts_by("$hit") {
            return false;
        }
        proof_decl! { let ghost nrows = _rows as nat; }
        proof_decl! { let ghost strict = switch(args_of(*call), "strict"@, true)->0; }
        proof_decl! { let ghost included = columns_included(args_of(*call))->0; }
        if file.as_str().unicode_len() == 0
            || !all_named(&fields)
            || !all_named(&columns)
            || self.tables.contains_key(file)
            || self.defines_table(file.as_str())
        {
            return false;
        }

        // A mark that a stage before left would be taken for one of this lookup's.
        proof_decl! { let ghost main_plan = flow.plan.formal(); }
        let main = std::mem::replace(&mut flow.plan, Plan::named(""));
        let main = self.without_mark(main, at);
        proof_decl! { let ghost input = main.formal(); }

        let (params, tests) = self.keys_of(&fields, &columns, &flow.cols, (cidr, glob), ignore, at);
        proof_decl! {
            let ghost keys = Seq::new(params@.len(), |i: int| params@[i].1);
            let ghost params_said = params@;
        }
        proof_decl! { let ghost h = How { mode: mode_of(cidr, glob), ignore: ignore }; }
        proof_with! { Ghost(h), Ghost(texts_of(columns@)) }
        let test = self.all_keys(tests, at);
        proof_decl! { let ghost cond = test; }
        let read = also_read(&columns, &include);
        let mark = self.one_row_of(file, &read, test, true, at);
        proof_decl! { let ghost marked = mark.formal(); }
        let not = self.no_hit(call.at, written);
        proof_decl! { let ghost none_found = not; }
        flow.plan = self.kept_unmarked(main, params, mark, not, at);

        proof! {
            let (file_, field_, column) = (file@, texts_of(fields@), texts_of(columns@));
            let shape = start.shape(query);
            let stage = looked_up(file_rows(file_), usual(h, field_, column, strict, nrows, included), false, "_now"@, true);
            let last = flow.plan.formal();
            assert(self.plans() == plans);
            lemma_plans_vendors(*self);
            lemma_plans_files(*self);

            assert(shape.query == query && shape.cols == start.cols.layout());
            let ways = start.cols.kept().1;
            assert(shape.by == super::super::super::flow::ways::by_keys(ways, false));
            assert(super::super::super::flow::ways::all_own(ways));
            assert forall|g: Ground, a: Record, b: Record|
                #![trigger (shape.also)(g, a), (shape.also)(g, b)]
                (shape.also)(g, a) && (forall|c: Text|
                    c != hit() ==> value_at(b, c) == #[trigger] value_at(a, c)) implies (shape.also)(
                g,
                b,
            ) by {
                lemma_still_present(start.cols.kept().0, a, b);
            }
            assert(flows(main_plan, plans, shape, was));
            assert forall|i: int| 0 <= i < keys.len() implies worth_there(
                plans,
                query,
                shape.cols,
                #[trigger] keys[i],
                field_of(field_[i]),
            ) by {
                assert(params_said[i].1 == keys[i]);
                assert(field_[i] == fields@[i]@);
                lemma_worth_there(plans, query, shape.cols, keys[i], field_of(field_[i]));
            }
            assert(keyed(field_, column));
            lemma_marks_said(last, input, marked, none_found, keys, params_said);
            assert(row_found(true) == super::super::super::unmatched::mark());
            lemma_look_up(last, input, marked, plans, none_found, cond, file_, keys);
            lemma_lookup(h, strict, nrows, included, last, main_plan, input, plans, shape, was, none_found, cond, file_, column, field_, keys, ways);
            flow.said@ = behind(was, stage);
            lemma_behind_closed(was, stage);

            // The stage is what the pages say of the call.
            lemma_says_unmatched(h, strict, nrows, included, _array, query, before, *call, depth, file_, field_, column, flow.cols.layout());
        }
        true
    }
}

verus! {

/// The kind of an `apply`: with `optional`, a row without any stays.
pub(super) open spec fn kind_of(optional: bool) -> crate::words::JoinKind {
    if optional {
        crate::words::JoinKind::Left
    } else {
        crate::words::JoinKind::Inner
    }
}

} // verus!
