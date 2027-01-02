//! `collect()` of one field with the default limit, as a function of `groupBy()`.
//!
//! The `group` lists the different texts of the field under a scratch column, a `map` puts
//! them together into the column of the field, and another drops the scratch column
//! (functions-collect). A stated `limit` and `multival` are left to the steps that are not
//! proved yet.
use opentide_core::ByteSpan;
use opentide_cql::reading::{Arg, Call};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, holds, value_at};
use vstd::prelude::*;

use crate::called;
use crate::esql::value::stored;
use crate::form::{Agg, Aggregate, From, Limit, Term};
use crate::placed;

use super::super::super::Flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general::{general_node, general_row};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_mapped::{
    lemma_general_at, lemma_general_holds, lemma_general_mapped_flows, remade, said_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_meant::answers;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::can_group;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::text_said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::lemma_behind_closed;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::set_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::{lemma_group_folds, on_none};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{lemma_put_together, says_collected, texts_listed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{lemma_says_texts, put_together, says_texts};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_count::a_row_of_none;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::said_by;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{Worth, reads_as_collected, reads_as_column, reads_as_columns};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{columns_named, typed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_noughts::set_names;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::sets_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sort_terms::{either_json, lemma_picks_open, picks, taken_of};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::gathered;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::only;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, as_function};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{
    collect_read, fields_in, item_reading, number_in, one_field_of, texts,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::rows_asked;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, switch};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::orders::all_named;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Asked, Events};
use super::super::super::{Columns, Lowerer};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
use super::super::folds::grouped_columns;
#[cfg(verus_keep_ghost)]
use super::super::folds::lemma_group_node;
use super::super::written::{each_once, given, names_written, text_written};
#[cfg(verus_keep_ghost)]
use super::collects_all::{
    lemma_collected_alone_flows, lemma_collected_folded, lemma_joined_for_alone, lemma_of_from_in,
    listed_said,
};
#[cfg(verus_keep_ghost)]
use super::lists::scratched;
#[cfg(verus_keep_ghost)]
use super::lists::written_as;
use super::lists::{COLLECTED_MOST, Column, Function};
#[cfg(verus_keep_ghost)]
use crate::cql::flow::bridge::lemma_worth_there;
#[cfg(verus_keep_ghost)]
use crate::cql::lemma_plans_vendors;
#[cfg(verus_keep_ghost)]
use crate::cql::read::known_number;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Choice, Keys, Plan};
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names};
use crate::words::OnEmpty;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;

verus! {

/// The field and the separator of `collect()`.
pub(super) open spec fn collected_parts(of: Function) -> (Text, Text) {
    match of {
        Function::Collected(field, separator) => (field@, separator@),
        _ => (Seq::empty(), Seq::empty()),
    }
}

/// A `group` with a scratch column for `collect()`, and the two `map`s over it, are a flow
/// of `groupBy()` with its functions.
pub(super) proof fn lemma_collected_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    names: Seq<Text>,
    said: Seq<Said>,
    finals: Seq<Text>,
    final_said: Seq<Said>,
    c: int,
    scratch: Text,
    field: Text,
    separator: Text,
    limit: formal::Json,
    most: u32,
    inner: Reading,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flow::flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && flow::worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        aggs.len() == names.len(),
        said.len() == names.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(names[k]),
                said[k],
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        // The columns: those behind the nodes are those of the `group`, but for one.
        0 <= c < finals.len(),
        names == finals.update(c, scratch),
        finals[c] == field,
        (fields + finals).no_duplicates(),
        (fields + names).no_duplicates(),
        column_of(scratch) != column_of(field),
        set.len() == 1,
        set[0].0@ == column_of(field),
        drop.map_values(|one: String| one@) == seq![column_of(scratch)],
        forall|w: World, here: Scope|
            holds(here.row, column_of(scratch)) ==> #[trigger] crate::told::worth(
                w,
                set[0].1,
                here,
                put_together(value_at(here.row, column_of(scratch)), separator),
            ),
        final_said.len() == finals.len(),
        said[c] == says_texts(field, COLLECTED_MOST as nat),
        final_said[c] == says_collected(field, COLLECTED_MOST as nat, separator),
        forall|j: int| 0 <= j < finals.len() && j != c ==> #[trigger] final_said[j] == said[j],
        t.by == flow::ways::by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(g, t, fields, finals, final_said, as_function(rows_asked(g), inner)),
        forall|q: Asked, before: Events, after: Events|
            aggregates::group_by(q, before, fields, as_function(q, inner), most as nat, after)
                ==> #[trigger] (reading.gives)(q, before, after),
    ensures
        flow::flows(dropped, names_p, t, flow::behind(may, alone(reading))),
{
    hide(general_node);
    hide(answers);
    let column = column_of(scratch);
    let gone = drop.map_values(|one: String| one@);
    let of = set_names(set);
    assert(of =~= seq![column_of(field)]);
    assert(gone =~= seq![column]);
    let vals = |e: Env, row: Record| seq![put_together(value_at(row, column), separator)];
    let turned = |e: Env, got: Seq<Value>| got.update(c, put_together(got[c], separator));
    lemma_remade(fields, names, finals, c, scratch, field, separator, vals, turned);
    assert forall|w: World, here: Scope, values: Seq<Value>, got: Seq<Value>, read: Events, i: int|
        #![trigger set[i], crate::told::worth(w, set[i].1, here, vals(w.env, here.row)[i]), said_all(said, w.env, read, got), general_row(fields, values, names, got)]
        values.len() == fields.len() && got.len() == names.len() && here.row == general_row(
            fields,
            values,
            names,
            got,
        ) && said_all(said, w.env, read, got) && 0 <= i < set.len() implies crate::told::worth(
        w,
        set[i].1,
        here,
        vals(w.env, here.row)[i],
    ) by {
        lemma_general_holds(fields, values, names, got, column);
        assert(names[c] == scratch);
    }
    assert forall|e: Env, read: Events, got: Seq<Value>|
        got.len() == names.len() && #[trigger] said_all(said, e, read, got) implies said_all(
        final_said,
        e,
        read,
        turned(e, got),
    ) by {
        assert forall|j: int| 0 <= j < final_said.len() implies (#[trigger] final_said[j])(
            e,
            read,
            turned(e, got)[j],
        ) by {
            assert(said[j](e, read, got[j]));
            if j == c {
                let kept = choose|kept: Seq<Text>| #[trigger]
                    aggregates::collected(read, field, COLLECTED_MOST as nat, kept) && got[c]
                        == texts_listed(kept);
                lemma_put_together(kept, separator);
                assert(aggregates::collected(read, field, COLLECTED_MOST as nat, kept));
            }
        }
    }
    assert forall|e: Env, row: Record| (#[trigger] vals(e, row)).len() == set.len() by {}
    lemma_general_mapped_flows(
        grouped,
        placed,
        mapped,
        again,
        dropped,
        input,
        set,
        drop,
        names_p,
        s,
        may,
        t,
        fields,
        pairs,
        aggs,
        names,
        said,
        finals,
        final_said,
        vals,
        turned,
        limit,
        most,
        inner,
        reading,
    );
}

/// The columns of `groupBy()` with `collect()` are made as the two `map`s make them.
proof fn lemma_remade(
    fields: Seq<Text>,
    names: Seq<Text>,
    finals: Seq<Text>,
    c: int,
    scratch: Text,
    field: Text,
    separator: Text,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
)
    requires
        0 <= c < finals.len(),
        names == finals.update(c, scratch),
        finals[c] == field,
        (fields + finals).no_duplicates(),
        (fields + names).no_duplicates(),
        column_of(scratch) != column_of(field),
        forall|e: Env, row: Record| #[trigger]
            vals(e, row) == seq![put_together(value_at(row, column_of(scratch)), separator)],
        forall|e: Env, got: Seq<Value>| #[trigger]
            turned(e, got) == got.update(c, put_together(got[c], separator)),
    ensures
        remade(
            fields,
            names,
            finals,
            seq![column_of(field)],
            seq![column_of(scratch)],
            vals,
            turned,
        ),
{
    reveal(remade);
    let of = seq![column_of(field)];
    let gone = seq![column_of(scratch)];
    let n = fields.len() as int;
    assert(of[0] == column_of(field));
    assert(gone[0] == column_of(scratch));
    assert forall|f: int| 0 <= f < fields.len() implies !gone.contains(
        column_of(#[trigger] fields[f]),
    ) && !of.contains(column_of(fields[f])) by {
        assert((fields + names)[f] == fields[f] && (fields + names)[n + c] == scratch);
        assert((fields + finals)[f] == fields[f] && (fields + finals)[n + c] == field);
        lemma_columns_apart(fields[f], scratch);
        lemma_columns_apart(fields[f], field);
    }
    assert forall|k: int| 0 <= k < finals.len() implies !gone.contains(
        column_of(#[trigger] finals[k]),
    ) && (of.contains(column_of(finals[k])) || names.contains(finals[k])) by {
        if k != c {
            assert((fields + names)[n + k] == finals[k] && (fields + names)[n + c] == scratch);
            lemma_columns_apart(finals[k], scratch);
            assert(names[k] == finals[k]);
        }
    }
    assert forall|j: int| 0 <= j < names.len() implies gone.contains(column_of(#[trigger] names[j]))
        || finals.contains(names[j]) by {
        if j != c {
            assert(finals[j] == names[j]);
        }
    }
    assert forall|i: int| 0 <= i < of.len() implies exists|k: int|
        0 <= k < finals.len() && column_of(#[trigger] finals[k]) == #[trigger] of[i] by {
        assert(column_of(finals[c]) == of[i]);
    }
    assert forall|e: Env, values: Seq<Value>, got: Seq<Value>, k: int|
        values.len() == fields.len() && got.len() == names.len() && 0 <= k
            < finals.len() implies #[trigger] turned(e, got)[k] == {
        let row = #[trigger] general_row(fields, values, names, got);
        let at = column_of(finals[k]);
        if of.contains(at) {
            vals(e, row)[crate::cql::flow::maps::last_of(of, at)]
        } else {
            value_at(row, at)
        }
    } by {
        let row = general_row(fields, values, names, got);
        let at = column_of(finals[k]);
        lemma_general_at(fields, values, names, got);
        assert(names[c] == scratch);
        if k == c {
            assert(of.contains(at));
            crate::cql::flow::layouts::lemma_last(of, at);
        } else {
            assert((fields + finals)[n + k] == finals[k] && (fields + finals)[n + c] == field);
            lemma_columns_apart(finals[k], field);
            assert(!of.contains(at));
            assert(names[k] == finals[k]);
        }
    }
}

/// No argument is of a parameter that is none of those the call was read to have.
proof fn lemma_not_given(args: Seq<(Text, Arg)>, parameters: Seq<Text>, name: Text)
    requires
        of_parameters(args, parameters),
        !parameters.contains(name),
    ensures
        argument(args, name) is None,
    decreases args.len(),
{
    if args.len() > 0 {
        assert(parameters.contains(args[0].0));
        assert forall|i: int| 0 <= i < args.skip(1).len() implies parameters.contains(
            (#[trigger] args.skip(1)[i]).0,
        ) by {
            assert(args.skip(1)[i] == args[i + 1]);
        }
        lemma_not_given(args.skip(1), parameters, name);
    }
}

} // verus!

/// The field and the separator of a call of `collect()` of one field, where it is one that
/// is proved here.
#[verus_spec(r =>
    ensures
        r matches Some((field, separator)) ==> field@.len() > 0 && (collect_read(
            args_of(*call),
            call.stray,
        ) matches Some(reading) && reads_as_column(
            reading,
            field@,
            Worth::Collected(field@, COLLECTED_MOST as nat, separator@),
        )),
)]
fn collect_parts(call: &Call) -> Option<(String, String)> {
    let parameters = ["fields", "separator"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        reveal_strlit("fields");
        reveal_strlit("separator");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["fields"@, "separator"@]);
    }
    given(call, "fields")?;
    let mut names = names_written(call, "fields")?;
    if names.len() != 1 {
        return None;
    }
    proof_decl! { let ghost all = texts_of(names@); }
    let field = names.pop()?;
    proof! { assert(all =~= seq![field@]); }
    if field.is_empty() {
        return None;
    }
    let separator = match given(call, "separator") {
        None => {
            let newline = "\n".to_owned();
            proof! {
                reveal_strlit("\n");
                assert(newline@ =~= seq!['\n']);
            }
            newline
        }
        Some(arg) => text_written(arg)?.clone(),
    };
    proof! {
        reveal_strlit("limit");
        reveal_strlit("fields");
        reveal_strlit("separator");
        reveal_strlit("\n");
        assert(!seq!["fields"@, "separator"@].contains("limit"@)) by {
            assert("fields"@.len() == 6 && "limit"@.len() == 5 && "separator"@.len() == 9);
        }
        assert(!seq!["fields"@, "separator"@].contains("multival"@)) by {
            reveal_strlit("multival");
            assert("multival"@.len() == 8);
        }
        lemma_not_given(args_of(*call), seq!["fields"@, "separator"@], "limit"@);
        lemma_not_given(args_of(*call), seq!["fields"@, "separator"@], "multival"@);
        let args = args_of(*call);
        assert(fields_in(args, "fields"@) == Some(seq![field@])) by {
            assert(all_named(seq![field@]));
        }
        assert(number_in(args, "limit"@, aggregates::collect_limit_default(), 1, None, None)
            == Some(COLLECTED_MOST as nat));
        assert(switch(args, "multival"@, true) == Some(true));
        assert(only(args, call.stray, seq!["fields"@, "limit"@, "multival"@, "separator"@])) by {
            let (few, more) = (seq!["fields"@, "separator"@], seq!["fields"@, "limit"@, "multival"@, "separator"@]);
            assert forall|i: int| 0 <= i < args.len() implies more.contains((#[trigger] args[i]).0) by {
                assert(few.contains(args[i].0));
                assert(more[0] == few[0] && more[3] == few[1]);
            }
        }
        let sep = match argument(args, "separator"@) {
            None => Some(aggregates::separator_default()),
            Some(arg) => crate::cql::stages::read::columns::spelled(arg),
        };
        assert(sep == Some(separator@)) by {
            if argument(args, "separator"@) is None {
                assert(separator@ =~= aggregates::separator_default());
            }
        }
        let reading = collect_read(args, call.stray)->Some_0;
        assert(collect_read(args, call.stray) is Some);
        assert(reading.columns =~= seq![(field@, false)]);
        let w = Worth::Collected(field@, COLLECTED_MOST as nat, separator@);
        assert forall|q: Asked, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == crate::cql::flow::folds_list::gives_by(
                w,
                q,
                before,
                field@,
                after,
            ) by {}
    }
    Some((field, separator))
}

/// The fields and the separator of a call of `collect()` of several fields.
#[verus_spec(r =>
    ensures
        r matches Some((names, separator)) ==> names@.len() >= 2 && (forall|k: int|
            0 <= k < names@.len() ==> (#[trigger] names@[k])@.len() > 0) && (collect_read(
            args_of(*call),
            call.stray,
        ) matches Some(reading) && reading.columns == crate::cql::stages::read::aggregates::texts(
            texts_of(names@),
        ) && forall|q: Asked, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == aggregates::collect(
                q,
                before,
                texts_of(names@),
                COLLECTED_MOST as nat,
                separator@,
                true,
                after,
            )),
)]
fn several_parts(call: &Call) -> Option<(Vec<String>, String)> {
    let parameters = ["fields", "separator"];
    if call.stray || !each_once(call, &parameters) {
        return None;
    }
    proof! {
        reveal_strlit("fields");
        reveal_strlit("separator");
        assert(parameters@.map_values(|one: &str| one@) =~= seq!["fields"@, "separator"@]);
    }
    given(call, "fields")?;
    let names = names_written(call, "fields")?;
    if names.len() < 2 || !all_given(&names) {
        return None;
    }
    proof_decl! { let ghost all = texts_of(names@); }
    let separator = match given(call, "separator") {
        None => {
            let newline = "\n".to_owned();
            proof! {
                reveal_strlit("\n");
                assert(newline@ =~= seq!['\n']);
            }
            newline
        }
        Some(arg) => text_written(arg)?.clone(),
    };
    proof! {
        reveal_strlit("limit");
        reveal_strlit("fields");
        reveal_strlit("separator");
        reveal_strlit("\n");
        assert(!seq!["fields"@, "separator"@].contains("limit"@)) by {
            assert("fields"@.len() == 6 && "limit"@.len() == 5 && "separator"@.len() == 9);
        }
        assert(!seq!["fields"@, "separator"@].contains("multival"@)) by {
            reveal_strlit("multival");
            assert("multival"@.len() == 8);
        }
        lemma_not_given(args_of(*call), seq!["fields"@, "separator"@], "limit"@);
        lemma_not_given(args_of(*call), seq!["fields"@, "separator"@], "multival"@);
        let args = args_of(*call);
        assert(fields_in(args, "fields"@) == Some(all));
        assert(number_in(args, "limit"@, aggregates::collect_limit_default(), 1, None, None)
            == Some(COLLECTED_MOST as nat));
        assert(switch(args, "multival"@, true) == Some(true));
        assert(only(args, call.stray, seq!["fields"@, "limit"@, "multival"@, "separator"@])) by {
            let (few, more) = (seq!["fields"@, "separator"@], seq!["fields"@, "limit"@, "multival"@, "separator"@]);
            assert forall|i: int| 0 <= i < args.len() implies more.contains((#[trigger] args[i]).0) by {
                assert(few.contains(args[i].0));
                assert(more[0] == few[0] && more[3] == few[1]);
            }
        }
        let sep = match argument(args, "separator"@) {
            None => Some(aggregates::separator_default()),
            Some(arg) => crate::cql::stages::read::columns::spelled(arg),
        };
        assert(sep == Some(separator@)) by {
            if argument(args, "separator"@) is None {
                assert(separator@ =~= aggregates::separator_default());
            }
        }
        let reading = collect_read(args, call.stray)->Some_0;
        assert(collect_read(args, call.stray) is Some);
        assert forall|q: Asked, before: Events, after: Events| #[trigger]
            (reading.gives)(q, before, after) == aggregates::collect(
                q,
                before,
                all,
                COLLECTED_MOST as nat,
                separator@,
                true,
                after,
            ) by {}
    }
    Some((names, separator))
}

/// Whether none of some names is empty.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> forall|k: int| 0 <= k < names@.len() ==> (#[trigger] names@[k])@.len() > 0,
)]
fn all_given(names: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            forall|k: int| 0 <= k < i ==> (#[trigger] names@[k])@.len() > 0,
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        if names[i].is_empty() {
            return false;
        }
        i += 1;
    }
    true
}

/// The columns of a call of `collect()` of several fields, each under its field's name.
#[verus_spec(r =>
    requires
        _item.is matches opentide_cql::reading::Given::Expr(x) && x.is matches opentide_cql::reading::Kind::Call(c) && c == *call,
        !call.negated,
        call.name@ == "collect"@,
    ensures
        r matches Some(columns) ==> written_as(*_item, columns@),
)]
fn several_columns(_item: &Arg, call: &Call) -> Option<Vec<Column>> {
    let (fields, separator) = several_parts(call)?;
    proof_decl! { let ghost sep = separator@; }
    let mut columns: Vec<Column> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= fields@.len(),
            columns@.len() == i,
            separator@ == sep,
            forall|k: int| 0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0,
            forall|k: int|
                0 <= k < i ==> (#[trigger] columns@[k]).name@ == fields@[k]@ && (columns@[k].of matches Function::Collected(
                    f,
                    by,
                ) && f@ == fields@[k]@ && by@ == sep),
        decreases fields@.len() - i,
    ))]
    while i < fields.len() {
        let name = fields[i].clone();
        let field = fields[i].clone();
        columns.push(Column {
            name,
            of: Function::Collected(field, separator.clone()),
            at: call.at,
        });
        i += 1;
    }
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("stats");
        reveal_strlit("range");
        reveal_strlit("stdDev");
        reveal_strlit("percentile");
        reveal_strlit("collect");
        reveal_strlit("selectLast");
        reveal_strlit("selectFromMax");
        reveal_strlit("selectFromMin");
        reveal_strlit("groupBy");
        reveal_strlit("appendAggregation");
        assert("collect"@.len() == 7 && "collect"@[0] == 'c');
        assert("count"@.len() == 5);
        assert(call.name@ != "count"@ && call.name@ != "avg"@);
        assert(call.name@ != "min"@ && call.name@ != "max"@);
        assert(one_field_of(call.name@) is None);
        let all = texts_of(fields@);
        let (names, worths) = (super::lists::names_of(columns@), super::lists::worths_of(columns@));
        assert(names =~= all);
        assert(typed(names, worths) =~= crate::cql::stages::read::aggregates::texts(all)) by {
            assert forall|k: int| 0 <= k < names.len() implies #[trigger] typed(names, worths)[k]
                == crate::cql::stages::read::aggregates::texts(all)[k] by {
                assert(worths[k] == super::lists::worth_of(columns@[k]));
            }
        }
        assert forall|k: int| 0 <= k < names.len() implies #[trigger] worths[k] == Worth::Collected(
            names[k],
            COLLECTED_MOST as nat,
            sep,
        ) by {
            assert(worths[k] == super::lists::worth_of(columns@[k]));
        }
        assert forall|k: int| 0 <= k < columns@.len() implies (#[trigger] columns@[k]).name@.len()
            > 0 && super::lists::named(columns@[k].of) by {
            assert(fields@[k]@.len() > 0);
        }
        assert forall|cols: Layout, depth: nat| depth < crate::cql::DEPTH implies (#[trigger] item_reading(
            cols,
            *_item,
            depth,
        ) matches Some(reading) && reads_as_columns(reading, names, worths)) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(super::super::super::stages::read::aggregates::called_reading, 2);
            assert(item_reading(cols, *_item, depth) == collect_read(args_of(*call), call.stray));
            let reading = collect_read(args_of(*call), call.stray)->Some_0;
            assert(reads_as_collected(reading, names, worths, COLLECTED_MOST as nat, sep));
        }
    }
    Some(columns)
}

/// The column of a call of `collect()` of one field, where it is one that is proved here.
#[verus_spec(r =>
    requires
        item.is matches opentide_cql::reading::Given::Expr(x) && x.is matches opentide_cql::reading::Kind::Call(c) && c == *call,
        !call.negated,
        call.name@ == "collect"@,
    ensures
        r matches Some(columns) ==> written_as(*item, columns@),
)]
pub(super) fn collect_columns(item: &Arg, call: &Call) -> Option<Vec<Column>> {
    let Some((field, separator)) = collect_parts(call) else {
        return several_columns(item, call);
    };
    proof_decl! { let ghost sep = separator@; }
    let name = field.clone();
    let column = Column {
        name,
        of: Function::Collected(field, separator),
        at: call.at,
    };
    proof! {
        reveal_strlit("count");
        reveal_strlit("sum");
        reveal_strlit("avg");
        reveal_strlit("min");
        reveal_strlit("max");
        reveal_strlit("stats");
        reveal_strlit("range");
        reveal_strlit("stdDev");
        reveal_strlit("percentile");
        reveal_strlit("collect");
        reveal_strlit("limit");
        reveal_strlit("multival");
        reveal_strlit("selectLast");
        reveal_strlit("selectFromMax");
        reveal_strlit("selectFromMin");
        reveal_strlit("groupBy");
        reveal_strlit("appendAggregation");
        reveal_strlit("\n");
        assert("collect"@.len() == 7 && "collect"@[0] == 'c');
        assert("count"@.len() == 5);
        assert(call.name@ != "count"@ && call.name@ != "avg"@);
        assert(call.name@ != "min"@ && call.name@ != "max"@);
        assert(one_field_of(call.name@) is None);
        assert forall|cols: Layout, depth: nat| depth < crate::cql::DEPTH implies (#[trigger] item_reading(
            cols,
            *item,
            depth,
        ) matches Some(reading) && reads_as_column(reading, column.name@, Worth::Collected(
            column.name@,
            COLLECTED_MOST as nat,
            sep,
        ))) by {
            reveal_with_fuel(item_reading, 2);
            reveal_with_fuel(super::super::super::stages::read::aggregates::called_reading, 2);
            assert(item_reading(cols, *item, depth) == collect_read(args_of(*call), call.stray));
        }
    }
    proof_decl! { let ghost one = column; }
    let columns = vec![column];
    proof! {
        assert(columns@ =~= seq![one]);
        assert(super::lists::names_of(columns@) =~= seq![one.name@]);
        assert(super::lists::worths_of(columns@) =~= seq![super::lists::worth_of(one)]);
    }
    Some(columns)
}

/// The place of a column of `collect()` or `sum()`, which have a scratch one, where there is one.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r matches Some(c) ==> c < columns@.len() && scratched(columns@[c as int].of),
        r is None ==> forall|k: int|
            0 <= k < columns@.len() ==> !(scratched((#[trigger] columns@[k]).of)),
)]
pub(super) fn collected_at(columns: &[Column]) -> Option<usize> {
    let mut i = 0;
    let mut found: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            found matches Some(c) ==> c < i && scratched(columns@[c as int].of),
            found is None ==> forall|k: int| 0 <= k < i ==> !(scratched((#[trigger] columns@[k]).of)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if matches!(&columns[i].of, Function::Collected(..) | Function::Sum(..)) && found.is_none()
        {
            proof! { assert(scratched(columns@[i as int].of)); }
            found = Some(i);
        }
        i += 1;
    }
    found
}

/// Whether there is one such column at most.
#[verus_verify]
#[verus_spec(r =>
    ensures
        r ==> forall|a: int, b: int|
            0 <= a < columns@.len() && 0 <= b < columns@.len() && scratched((#[trigger] columns@[a]).of)
                && scratched((#[trigger] columns@[b]).of) ==> a == b,
)]
pub(super) fn one_collected(columns: &[Column]) -> bool {
    let mut i = 0;
    let mut seen: Option<usize> = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= columns@.len(),
            seen matches Some(c) ==> c < i && scratched(columns@[c as int].of) && forall|k: int|
                0 <= k < i && scratched((#[trigger] columns@[k]).of) ==> k == c,
            seen is None ==> forall|k: int| 0 <= k < i ==> !(scratched((#[trigger] columns@[k]).of)),
        decreases columns@.len() - i,
    ))]
    while i < columns.len() {
        if let Function::Collected(..) | Function::Sum(..) = &columns[i].of {
            if seen.is_some() {
                return false;
            }
            seen = Some(i);
        }
        i += 1;
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// The aggregate of `collect()`: the different texts of the field, as many as the
    /// default limit allows, under `scratch`.
    #[verus_spec(r =>
        with
            Ghost(s): Ghost<flow::Shape>,
        requires
            s.cols == cols.layout(),
            s.query == self.query@,
            field@.len() > 0,
            !known_number(cols.layout(), field@),
        ensures
            says_in(
                self.plans(),
                s,
                crate::form::Value::formal(r),
                column_of(scratch@),
                says_texts(field@, COLLECTED_MOST as nat),
            ),
    )]
    pub(super) fn collected_aggregate(
        &self,
        scratch: &str,
        field: &str,
        cols: &Columns,
        at: ByteSpan,
    ) -> Aggregate {
        let column = stored(scratch);
        let read = self.key(field, cols, at);
        proof_decl! { let ghost term = read; }
        proof! {
            lemma_plans_vendors(*self);
            lemma_worth_there(
                self.plans(),
                self.query@,
                cols.layout(),
                term,
                text_said(field@),
            );
        }
        let aggregate = Aggregate::new(&column, Agg::Set(read));
        let limit = Limit::by(From::Default, COLLECTED_MOST);
        proof_decl! { let ghost stated = crate::form::Value::formal(limit); }
        let aggregate = aggregate.with("max", limit);
        proof_decl! { let ghost m1 = crate::form::Value::formal(aggregate); }
        let aggregate = aggregate.with("empty", "missing");
        proof_decl! { let ghost m2 = crate::form::Value::formal(aggregate); }
        let aggregate = aggregate.at(self.s.place(at), self.s.via());
        proof! {
            assert(column@ == column_of(scratch@));
            assert(stated == crate::made::nodes::by_whom(
                crate::form::Value::formal(COLLECTED_MOST),
                From::Default,
            ));
            lemma_says_texts(
                self.plans(),
                s,
                crate::form::Value::formal(aggregate),
                column@,
                field@,
                term,
                COLLECTED_MOST,
                stated,
                m1,
                m2,
            );
        }
        aggregate
    }

    /// The texts of the list under `scratch`, put together with the separator.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: opentide_semantics::env::Scope|
                holds(here.row, column_of(scratch@)) ==> #[trigger] crate::told::worth(
                    w,
                    r,
                    here,
                    put_together(value_at(here.row, column_of(scratch@)), separator@),
                ),
    )]
    pub(super) fn together_term(&self, scratch: &str, separator: &str, at: ByteSpan) -> Term {
        let column = stored(scratch);
        let read = Term::field(&column, None);
        proof_decl! { let ghost read_made = read; }
        let read = placed::term(&self.s, read, at);
        proof_decl! { let ghost read_g = read; }
        let by = Term::text(separator);
        proof_decl! { let ghost by_made = by; }
        let by = placed::term(&self.s, by, at);
        proof_decl! { let ghost by_g = by; }
        let joined = called::join(read, by);
        proof_decl! { let ghost joined_g = joined; }
        let r = placed::term(&self.s, joined, at);
        proof! {
            assert forall|w: World, here: opentide_semantics::env::Scope|
                holds(here.row, column_of(scratch@)) implies #[trigger] crate::told::worth(
                    w,
                    r,
                    here,
                    put_together(value_at(here.row, column_of(scratch@)), separator@),
                ) by {
                let c = column_of(scratch@);
                let got = opentide_semantics::value::one(value_at(here.row, c));
                assert forall|x: opentide_semantics::module::Term| #[trigger]
                    crate::made::says_term(read_g.formal(), x) implies x
                    == opentide_semantics::module::Term::Field(c, None) by {
                    assert(crate::made::says_term(read_made.formal(), x));
                }
                crate::cql::flow::folds_collect::lemma_column_term_worth(w, read_g, here, c);
                assert forall|x: opentide_semantics::module::Term| #[trigger]
                    crate::made::says_term(by_g.formal(), x) implies x
                    == opentide_semantics::module::Term::Const(Value::Str(separator@)) by {
                    assert(crate::made::says_term(by_made.formal(), x));
                }
                crate::told::lemma_text_worth(w, by_g, here, separator@);
                let v = put_together(value_at(here.row, c), separator@);
                assert(crate::told::worth(w, joined_g, here, v));
                assert forall|x: opentide_semantics::module::Term| #[trigger]
                    crate::made::says_term(r.formal(), x) implies crate::told::gives(
                    w,
                    x,
                    here,
                    v,
                ) by {
                    assert(crate::made::says_term(joined_g.formal(), x));
                }
            }
        }
        r
    }
}

#[verus_verify]
impl Lowerer<'_> {
    /// `collect()` of one field as a stage: a `group` of all rows that lists the texts under a
    /// scratch column, a `map` that puts them together and one that drops the column. Where
    /// the call is another, or the field holds a number, the flow is as it was.
    #[verus_spec(r =>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans()) && staged(*final(flow))
                && (collect_read(args_of(*call), call.stray) matches Some(reading)
                && final(flow).may() == flow::behind(old(flow).may(), alone(reading))
                && final(flow).cols.layout() == sets_in(gathered(), reading.columns)),
            !r ==> *final(flow) == *old(flow),
    )]
    #[expect(clippy::too_many_lines, reason = "most of its lines are its proof")]
    pub(in crate::cql) fn collect_step(
        &mut self,
        call: &Call,
        flow: &mut Flow,
        at: ByteSpan,
    ) -> bool {
        let Some((field, separator)) = collect_parts(call) else {
            return false;
        };
        let column = Column {
            name: field.clone(),
            of: Function::Collected(field.clone(), separator.clone()),
            at: call.at,
        };
        proof_decl! { let ghost one = column; }
        let columns = vec![column];
        proof! { assert(columns@[0] == one); }
        if !self.counts_texts(columns.as_slice(), &flow.cols, at) {
            return false;
        }
        proof! {
            assert(columns@[0].of matches Function::Collected(f, _) && f@ == field@);
            assert(!known_number(flow.cols.layout(), field@));
        }
        let scratch = self.name("values");
        if scratch.is_empty() || scratch.as_str() == field.as_str() {
            return false;
        }
        proof_decl! {
            let ghost was = *flow;
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = was.shape(query);
            let ghost names = seq![field@];
            let ghost under_names = seq![scratch@];
            let ghost w = Worth::Collected(field@, COLLECTED_MOST as nat, separator@);
            let ghost said: Seq<Said> = seq![says_texts(field@, COLLECTED_MOST as nat)];
        }
        proof_with! { Ghost(s) }
        let aggregate = self.collected_aggregate(scratch.as_str(), field.as_str(), &flow.cols, at);
        proof_decl! {
            let ghost counted = aggregate.formal();
        }
        let why = self.open_value("empty_aggregate");
        let empty = Choice::open(&why, OnEmpty::Row, OnEmpty::None);
        let aggs = vec![aggregate];
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
            let ghost on = empty.formal();
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let group = input.group(Keys::None, aggs, empty);
        proof_decl! { let ghost node = group.formal(); }
        proof! {
            assert(Keys::<(String, Term)>::None.of() =~= Seq::empty());
            assert(crate::made::each_pair(Seq::<(String, Term)>::empty())->List_0 =~= Seq::empty());
            assert(listed =~= seq![counted]);
            lemma_group_node(node, under, counted, on);
        }
        flow.plan = placed::plan(&self.s, group, at);
        proof_decl! { let ghost placed_g = flow.plan.formal(); }
        let term = self.together_term(scratch.as_str(), separator.as_str(), at);
        let made = vec![(stored(field.as_str()), term)];
        proof_decl! { let ghost set_g = made@; }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        let mapped = input.map(made);
        proof_decl! { let ghost mapped_g = mapped.formal(); }
        let again = placed::plan(&self.s, mapped, at);
        proof_decl! { let ghost again_g = again.formal(); }
        let gone = vec![stored(scratch.as_str())];
        proof_decl! { let ghost gone_g = gone@; }
        let dropped = again.without(gone);
        proof_decl! { let ghost dropped_g = dropped.formal(); }
        flow.plan = placed::plan(&self.s, dropped, at);
        self.closes(&flow.cols);
        let mut cols = grouped_columns();
        cols.set(field.as_str(), false);
        flow.cols = cols;
        flow.aggregated = true;
        proof! {
            let reading = collect_read(args_of(*call), call.stray)->Some_0;
            assert(reading.columns =~= seq![(field@, false)]);
            assert(typed(names, seq![w]) =~= reading.columns);
            reveal_strlit("cql:");
            reveal_strlit("empty_aggregate");
            reveal_strlit("cql:empty_aggregate");
            assert("cql:"@ + "empty_aggregate"@ =~= "cql:empty_aggregate"@);
            OnEmpty::Row.lemma_reads();
            OnEmpty::None.lemma_reads();
            lemma_picks_open::<OnEmpty>(why, OnEmpty::Row, OnEmpty::None);
            assert forall|e: Env| #[trigger]
                picks::<OnEmpty>(on, e, on_none(a_row_of_none()(e))) by {
                assert(picks::<OnEmpty>(
                    either_json(why, OnEmpty::Row.formal(), OnEmpty::None.formal()),
                    e,
                    taken_of(e, why.name(), OnEmpty::Row, OnEmpty::None),
                ));
            }
            lemma_of_from_in(plans, s, counted, column_of(scratch@), said[0]);
            let under_cols = columns_named(under_names);
            assert(under_cols =~= seq![column_of(scratch@)]);
            lemma_group_folds(
                node,
                under,
                plans,
                s,
                was.said@,
                seq![counted],
                on,
                a_row_of_none(),
                under_cols,
                said,
            );
            assert(under_names =~= names.update(0, scratch@));
            assert(!names.contains(scratch@));
            assert(column_of(scratch@) != column_of(field@)) by {
                lemma_columns_apart(scratch@, field@);
            }
            assert(gone_g.map_values(|one: String| one@) =~= seq![column_of(scratch@)]);
            lemma_joined_for_alone(said, names, under_names, w, scratch@, field@, separator@);
            assert(under_names.update(0, field@) =~= names);
            lemma_collected_folded(
                node,
                placed_g,
                mapped_g,
                again_g,
                dropped_g,
                set_g,
                gone_g,
                plans,
                s,
                was.said@,
                a_row_of_none(),
                listed_said(names, seq![w]),
                under_names,
                said,
                0,
                scratch@,
                field@,
                |e: Env, v: Value| put_together(v, separator@),
                |v: Value| true,
            );
            let t = flow.shape(query);
            assert(t.cols == set_in(gathered(), field@, false));
            assert(sets_in(gathered(), reading.columns) == t.cols) by {
                assert(reading.columns.drop_last() =~= Seq::empty());
                reveal_with_fuel(sets_in, 2);
            }
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(flow.cols.kept().0 =~= Set::empty());
            assert forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0.contains(field@) == false);
            }
            let behind = flow::behind(was.said@, alone(reading));
            lemma_collected_alone_flows(dropped_g, plans, s, was.said@, t, reading, field@, w);
            lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind);
            flow.said@ = behind;
            lemma_behind_closed(was.said@, alone(reading));
            assert(flow.told(query, plans));
            assert(staged(*flow));
        }
        true
    }
}
