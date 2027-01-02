//! The commands that only the engine computes (`DISSECT`, `ENRICH`, a `GROK` whose
//! pattern no module can write, `SAMPLE`): that the box the lowering makes of one gives
//! what [`stages`](super::stages) says of the command.
//!
//! Both sides ask the same engine, each in its own words: `stages` by the command's text
//! and the values of its parts, a module by the parts alone. [`answers_rows`] is the one
//! premise on that: for the same values the box answers with the columns that `stages` is
//! told. It is to a command what `agrees_calls` is to a function. All else is proved: that
//! the box asks with the values of its parts, and what comes of the rows, their order,
//! their events and their other columns.
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_esql::reading::{Given, Grok, Other};
use opentide_semantics::env::{
    Ask, Fate, Reply, Scope, Stop, Table, Tuple, each as each_of, each_row,
};
use opentide_semantics::equation::box_is;
use opentide_semantics::form;
use opentide_semantics::json as formal;
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::meaning::{
    World, added, answered, arguments, columns_of, reply, said_of_one, table, tables,
};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_arguments, nth_argument};
use opentide_semantics::value::{Record, Text, Value, holds, one, over, own, value_at};
use opentide_semantics::words::{BoxRows, Word};
use vstd::prelude::*;

use super::call_proof::gives_term;
use super::columns_proof::{
    apart, cols_stand, flat, flat_row, known_to, lemma_doubled_one, lemma_flat_reads,
    lemma_gives_remade, lemma_over_flat, lemma_own_unmarked, lemma_place_named, lemma_same_keys,
    lemma_sort_own, lemma_stored_kinds, lemma_texts_in, lemma_tidy_remade, lemma_unsorted_at,
    named_turns, no_other, remade_tuple, remakes, row_moves, row_stands, seen, standing, texts_in,
    tidy, tidy_row,
};
use super::evaluated_proof::{lemma_gives_more, plain};
use super::expr::Lower;
use super::fits::{
    cols_of, covered, fits, proved, said_single, singles_hold, steady, written_only,
};
use super::meaning::{self, Column, Columns, read, source_at, stored, value};
use super::renamed_proof::lemma_put_at;
use super::sorted_proof::{Turns, allowed, in_turn, is_own, turn_values, turned, unsorted};
use super::sorts_proof::lemma_read_more;
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{
    Flow, Told, as_record, ask, asked, columns_command, filled, of_events, of_one_row, on,
    part_value, picks, sample_command, set_names, text_at, with_unknown,
};
use super::value::{Ty, doubled};
use crate::form::{Argument, Boxed, Plan, Term, Value as _};
use crate::made::nodes::{box_node_says, is_node, lemma_placed_box_says};
use crate::made::{
    argument_says, arguments_say, box_says, dressed, each, plainly, put_in, says_plan, says_term,
};
use crate::told::{argument_gives, gives as term_gives, lemma_each, lemma_plain_gives};

verus! {

// The node of a command -------------------------------------------------------------------
/// Whether a plan is a box of this name over these inputs, with these arguments.
pub(super) open spec fn stage_read(
    p: means::Plan,
    inputs: Seq<Json>,
    name: Text,
    args: Seq<Argument>,
    rows: BoxRows,
    sets: Option<Seq<Text>>,
) -> bool {
    p matches means::Plan::Opaque { call, inputs: over, rows: how, sets: names } && {
        &&& call.name == name
        &&& arguments_say(args, call.args)
        &&& over.len() == inputs.len()
        &&& forall|i: int| 0 <= i < over.len() ==> says_plan(inputs[i], #[trigger] over[i])
        &&& how == rows
        &&& names == sets
    }
}

/// The word for how a box answers is read as it.
proof fn lemma_rows_word(rows: BoxRows)
    ensures
        form::word_of::<BoxRows>(rows.formal()) == Some(rows),
{
    letters!["each" "some" "any"];
    assert forall|other: BoxRows| #[trigger] other.word() == rows.word() implies other == rows by {
        assert("each"@[0] != "some"@[0]);
    }
    assert(opentide_semantics::json::value_of(rows.formal()) == rows.word());
    opentide_semantics::alike::lemma_word(rows, rows.formal());
}

/// The columns that a stage's box says it sets.
pub(super) open spec fn sets_in(sets: Option<Seq<String>>) -> Option<Seq<Text>> {
    match sets {
        Some(names) => Some(texts_in(names)),
        None => None,
    }
}

/// A box over plans is read as itself, wherever it stands.
pub(super) proof fn lemma_stage_read(
    of: Boxed,
    inputs: Seq<Plan>,
    rows: BoxRows,
    sets: Option<Seq<String>>,
    node: Json,
    placed: Json,
    j: Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, each(inputs))).push(("rows"@, rows.formal())),
        ),
        dressed(placed, node),
        match sets {
            Some(names) => put_in(placed, "sets"@, each(names), j),
            None => j == placed,
        },
    ensures
        stage_read(
            p,
            inputs.map_values(|x: Plan| x.formal()),
            of.name@,
            of.args@,
            rows,
            sets_in(sets),
        ),
{
    let more = match sets {
        Some(names) => Some(each(names)),
        None => None,
    };
    lemma_placed_box_says(of, each(inputs), rows.formal(), more, node, placed, j, p);
    lemma_rows_word(rows);
    if let Some(names) = sets {
        lemma_texts_in(names);
    }
    let over = p->Opaque_inputs;
    assert forall|i: int| 0 <= i < over.len() implies says_plan(
        inputs.map_values(|x: Plan| x.formal())[i],
        #[trigger] over[i],
    ) by {
        assert(each(inputs)->List_0[i] == inputs[i].formal());
    }
}

// The parts of a command -------------------------------------------------------------------
/// Whether an argument of a box is a part of a command: its value, or its text.
pub(super) open spec fn gives_part(l: Lower<'_>, a: Argument, part: Given) -> bool {
    a matches Argument::Of(x) && plainly(x.formal()) && match part {
        Given::Value(e) => gives_term(l, x, e, plain()),
        Given::Text(at) => forall|t: means::Term| #[trigger]
            says_term(x.formal(), t) ==> t == means::Term::Const(
                Value::Str(source_at(l.text@, at)),
            ),
    }
}

/// The same of each part.
pub(super) open spec fn gives_parts(l: Lower<'_>, args: Seq<Argument>, parts: Seq<Given>) -> bool {
    &&& args.len() == parts.len()
    &&& forall|i: int| 0 <= i < args.len() ==> gives_part(l, #[trigger] args[i], parts[i])
}

/// Whether each value among the parts is an expression that is proved.
pub(super) open spec fn readable(parts: Seq<Given>) -> bool {
    forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i] matches Given::Value(e) ==> proved(e)
            && !written_only(e))
}

/// What a command is asked with on a row.
pub(super) open spec fn part_values(t: Told, cols: Columns, parts: Seq<Given>, row: Record) -> Seq<
    Value,
> {
    Seq::new(parts.len(), |i: int| part_value(t, cols, row, parts[i]))
}

/// What the lowering and the meaning agree on in the parts, on a row, and that these read
/// nothing of the columns of the last `SORT`.
pub(super) open spec fn parts_row_ok(
    t: Told,
    cols: Columns,
    parts: Seq<Given>,
    row: Record,
) -> bool {
    let q = asked(t, cols, row);
    forall|i: int|
        0 <= i < parts.len() ==> (#[trigger] parts[i] matches Given::Value(e) ==> covered(
            q,
            false,
            e,
        ) && steady(q, plain(), e) && value(asked(t, cols, unsorted(row)), e) == value(q, e))
}

/// Whether the parts agree on the rows that a plan gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_parts(j: Json, h: How, cols: Columns, parts: Seq<Given>) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> parts_row_ok(h.t, cols, parts, (#[trigger] rows[i]).row))
}

/// The arguments of a box are worth the parts of the command.
#[verifier::spinoff_prover]
proof fn lemma_part_values(
    l: Lower<'_>,
    args: Seq<Argument>,
    xs: Seq<means::Argument>,
    parts: Seq<Given>,
    h: How,
    w: World,
    at: Scope,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        is_read(h, w),
        gives_parts(l, args, parts),
        arguments_say(args, xs),
        singles_hold(asked(h.t, cols_of(l.env), at.row)),
        parts_row_ok(h.t, cols_of(l.env), parts, at.row),
    ensures
        arguments(w, xs, at) == Ok::<Seq<Value>, Stop>(
            part_values(h.t, cols_of(l.env), parts, at.row),
        ),
{
    hide(covered);
    hide(steady);
    hide(value);
    hide(singles_hold);
    let cols = cols_of(l.env);
    let values = part_values(h.t, cols, parts, at.row);
    let f = nth_argument(w, xs, at);
    lemma_arguments(w, xs, at);
    lemma_each(xs.len(), f);
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] f(i) == Ok::<Value, Stop>(
        values[i],
    ) by {
        let here = at.part(i as nat);
        assert(gives_part(l, args[i], parts[i]));
        assert(argument_says(args[i], xs[i]));
        let x = match args[i] {
            Argument::Of(x) => x,
            _ => arbitrary(),
        };
        let t = xs[i]->Term_1;
        assert(says_term(x.formal(), t));
        match parts[i] {
            Given::Value(e) => {
                let q = asked(h.t, cols, at.row);
                assert(fits(l, q, w, here));
                assert(crate::told::filled::stays_worth(w, x, here, value(q, e)));
                assert(crate::told::filled::elsewhere(here, here));
                assert(crate::told::worth(w, x, here, value(q, e)));
            },
            Given::Text(_) => {
                lemma_plain_gives(w, t, here, values[i]);
            },
        }
        assert(term_gives(w, t, here, values[i]));
        reveal(crate::told::gives);
        assert(crate::told::alike(here, here));
    }
    let of = each_of(xs.len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < of.len() implies of[i] == values[i] by {
        assert(f(i) == Ok::<Value, Stop>(of[i]));
    }
    assert(of =~= values);
}

// What the engine answers ------------------------------------------------------------------
/// **The premise on the engine.** For the values that the parts have on a row, the box of
/// this name answers, whatever table it stands over and wherever, and under each name that
/// the command sets it has what `stages` is told of the command.
///
/// It says nothing of a cluster that fails: Elasticsearch then gives no result at all.
#[verifier::opaque]
pub(super) open spec fn answers_rows(
    t: Told,
    cols: Columns,
    name: Text,
    parts: Seq<Given>,
    names: Seq<Text>,
    said: spec_fn(Record) -> Value,
) -> bool {
    &&& forall|q: Ask, row: Record|
        #![trigger (t.env.boxes)(q), part_values(t, cols, parts, row)]
        q.call.name == name && q.args == part_values(t, cols, parts, row) ==> ((t.env.boxes)(
            q,
        ) matches Reply::Gives(v) && forall|i: int|
            0 <= i < names.len() ==> value_at(columns_of(v), doubled(#[trigger] names[i]))
                == value_at(
                as_record(said(row)),
                names[i],
            ))
        // A column of Elasticsearch holds no map and no list of lists.
    &&& forall|row: Record, i: int|
        0 <= i < names.len() ==> flat(
            value_at(as_record(#[trigger] said(row)), #[trigger] names[i]),
        )
}

// The columns that a command sets --------------------------------------------------------------
/// The columns of the lowering after a command that sets these: each under its own name.
pub(super) open spec fn filled_columns(cols: Columns, names: Seq<Text>) -> Columns
    decreases names.len(),
{
    if names.len() == 0 {
        cols
    } else {
        let before = filled_columns(cols, names.drop_last());
        Columns {
            known: before.known.insert(
                names.last(),
                Column { stored: doubled(names.last()), ty: Ty::Unknown, single: false },
            ),
            ..before
        }
    }
}

/// What the two know of a column after such a command.
proof fn lemma_filled_columns(cols: Columns, names: Seq<Text>, name: Text)
    ensures
        ({
            let (a, b) = (with_unknown(cols, names), filled_columns(cols, names));
            &&& a.open == cols.open && a.ecs == cols.ecs && a.clock == cols.clock
            &&& b.open == cols.open && b.ecs == cols.ecs && b.clock == cols.clock
            &&& a.known.contains_key(name) == (names.contains(name) || cols.known.contains_key(
                name,
            ))
            &&& b.known.contains_key(name) == a.known.contains_key(name)
            &&& stored(a, name) == stored(cols, name)
            &&& if names.contains(name) {
                &&& b.known[name] == Column {
                    stored: doubled(name),
                    ty: Ty::Unknown,
                    single: false,
                }
                &&& a.known[name].ty == Ty::Unknown && !a.known[name].single
            } else {
                cols.known.contains_key(name) ==> a.known[name] == cols.known[name] && b.known[name]
                    == cols.known[name]
            }
        }),
    decreases names.len(),
{
    if names.len() > 0 {
        let rest = names.drop_last();
        lemma_filled_columns(cols, rest, name);
        lemma_filled_columns(cols, rest, names.last());
        assert(rest.push(names.last()) =~= names);
        if rest.contains(name) {
            assert(names[rest.index_of(name)] == name);
        }
        if names.contains(name) && name != names.last() {
            assert(rest[names.index_of(name)] == name);
        }
        assert(names[names.len() - 1] == names.last());
    }
}

/// What the two know of a column after a command that sets some: `stages` has each where the
/// row had it, and the lowering under its own name, both of one type. Every other is as it was.
pub(super) open spec fn fills_at(
    cols: Columns,
    names: Seq<Text>,
    meant: Columns,
    after: Columns,
    name: Text,
) -> bool {
    &&& meant.open == cols.open && meant.clock == cols.clock && meant.ecs == cols.ecs
    &&& after.open == cols.open && after.clock == cols.clock && after.ecs == cols.ecs
    &&& meant.known.contains_key(name) == (names.contains(name) || cols.known.contains_key(name))
    &&& after.known.contains_key(name) == meant.known.contains_key(name)
    &&& stored(meant, name) == stored(cols, name)
    &&& if names.contains(name) {
        &&& after.known[name].stored == doubled(name)
        &&& meant.known[name].ty == after.known[name].ty
        &&& meant.known[name].single == after.known[name].single
    } else {
        cols.known.contains_key(name) ==> meant.known[name] == cols.known[name] && after.known[name]
            == cols.known[name]
    }
}

/// The same of every name.
pub(super) open spec fn fills(
    cols: Columns,
    names: Seq<Text>,
    meant: Columns,
    after: Columns,
) -> bool {
    forall|name: Text| #[trigger] fills_at(cols, names, meant, after, name)
}

/// What a row is made with, beside what `stages` says of it: the same up to a list of one,
/// each value flat.
pub(super) open spec fn says_same(
    names: Seq<Text>,
    said: spec_fn(Record) -> Value,
    had: spec_fn(Record) -> Value,
) -> bool {
    forall|row: Record, i: int|
        0 <= i < names.len() ==> flat(#[trigger] value_at(as_record(had(row)), names[i])) && one(
            value_at(as_record(had(row)), names[i]),
        ) == one(value_at(as_record(said(row)), names[i]))
}

/// What is said to hold no list holds none, of a row where the columns before hold what is
/// said of them.
pub(super) open spec fn singles_kept(
    t: Told,
    cols: Columns,
    names: Seq<Text>,
    after: Columns,
    had: spec_fn(Record) -> Value,
    row: Record,
) -> bool {
    tidy_row(cols, row) && singles_hold(asked(t, cols, row)) ==> forall|i: int|
        0 <= i < names.len() && after.known[#[trigger] names[i]].single ==> !(one(
            value_at(as_record(had(unsorted(row))), names[i]),
        ) is List)
}

/// What `stages` makes of a row has under each name that the command sets what it is told,
/// and the others as they were.
proof fn lemma_filled_at(row: Record, cols: Columns, names: Seq<Text>, said: Record, name: Text)
    requires
        apart(cols),
    ensures
        value_at(filled(row, cols, names, said), stored(cols, name)) == if names.contains(name) {
            value_at(said, name)
        } else {
            value_at(row, stored(cols, name))
        },
    decreases names.len(),
{
    if names.len() > 0 {
        let rest = names.drop_last();
        lemma_filled_at(row, cols, rest, said, name);
        lemma_put_at(
            filled(row, cols, rest, said),
            stored(cols, names.last()),
            value_at(said, names.last()),
            stored(cols, name),
        );
        if rest.contains(name) {
            assert(names[rest.index_of(name)] == name);
        }
        if names.contains(name) && name != names.last() {
            assert(rest[names.index_of(name)] == name);
        }
        assert(names[names.len() - 1] == names.last());
    }
}

/// The columns that the box adds to a row.
pub(super) open spec fn told_columns(names: Seq<Text>, said: Record) -> Record {
    Seq::new(names.len(), |i: int| (doubled(names[i]), value_at(said, names[i])))
}

/// A row with the columns that the box adds.
pub(super) open spec fn told_row(names: Seq<Text>, said: spec_fn(Record) -> Value) -> spec_fn(
    Record,
) -> Record {
    |row: Record| over(row, told_columns(names, as_record(said(unsorted(row)))))
}

/// What such a row has under a name.
proof fn lemma_told_at(row: Record, names: Seq<Text>, said: Record, s: Text)
    ensures
        forall|name: Text| #[trigger]
            names.contains(name) && s == doubled(name) ==> value_at(
                over(row, told_columns(names, said)),
                s,
            ) == value_at(said, name),
        (forall|i: int| 0 <= i < names.len() ==> doubled(#[trigger] names[i]) != s) ==> value_at(
            over(row, told_columns(names, said)),
            s,
        ) == value_at(row, s),
{
    let set = told_columns(names, said);
    lemma_over(row, set, s);
    lemma_place_named(set, s);
    if holds(set, s) {
        let i = opentide_semantics::value::place(set, s);
        assert(set[i].0 == doubled(names[i]));
        assert forall|name: Text| #[trigger] names.contains(name) && s == doubled(name) implies name
            == names[i] by {
            lemma_doubled_one(name, names[i]);
        }
    }
    assert forall|name: Text| #[trigger] names.contains(name) && s == doubled(name) implies holds(
        set,
        s,
    ) by {
        assert(set[names.index_of(name)].0 == s);
    }
}

/// A row that the box filled reads as the one that `stages` filled.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_told_row(
    t: Told,
    by: Turns,
    cols: Columns,
    names: Seq<Text>,
    meant: Columns,
    after: Columns,
    said: spec_fn(Record) -> Value,
    had: spec_fn(Record) -> Value,
    row: Record,
)
    requires
        apart(cols),
        named_turns(by),
        fills(cols, names, meant, after),
        says_same(names, said, had),
        singles_kept(t, cols, names, after, had, row),
    ensures
        row_moves(
            t,
            by,
            cols,
            meant,
            after,
            |r: Record| filled(r, cols, names, as_record(said(r))),
            told_row(names, had),
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(after, told_row(names, had)(row)),
{
    if tidy_row(cols, row) {
        let of = as_record(had(unsorted(row)));
        let meant_of = as_record(said(unsorted(row)));
        let set = told_columns(names, of);
        let made = over(row, set);
        let sem = filled(unsorted(row), cols, names, meant_of);
        assert(flat_row(set)) by {
            assert forall|i: int| 0 <= i < set.len() implies flat((#[trigger] set[i]).1) by {
                assert(flat(value_at(as_record(had(unsorted(row))), names[i])));
            }
        }
        lemma_over_flat(row, set);
        assert forall|s: Text| own(s) implies #[trigger] value_at(made, s) == value_at(row, s) by {
            lemma_told_at(row, names, of, s);
            lemma_sort_own(s);
            assert forall|i: int| 0 <= i < names.len() implies doubled(#[trigger] names[i])
                != s by {
                lemma_stored_kinds(cols, names[i]);
            }
        }
        assert forall|k: int| 0 <= k < by.len() implies value_at(made, (#[trigger] by[k]).0)
            == value_at(row, by[k].0) by {
            lemma_sort_own(by[k].0);
        }
        lemma_own_unmarked(row, made);
        lemma_same_keys(by, made, row);
        assert forall|name: Text| !names.contains(name) implies value_at(
            made,
            #[trigger] doubled(name),
        ) == value_at(row, doubled(name)) by {
            lemma_told_at(row, names, of, doubled(name));
            assert forall|i: int| 0 <= i < names.len() implies doubled(#[trigger] names[i])
                != doubled(name) by {
                lemma_doubled_one(names[i], name);
            }
        }
        assert forall|name: Text| !names.contains(name) implies value_at(
            made,
            #[trigger] stored(cols, name),
        ) == value_at(row, stored(cols, name)) by {
            lemma_stored_kinds(cols, name);
        }
        let own_row = unsorted(made);
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(meant, sem, name) == seen(after, own_row, name)
                || !known_to(after, name) && value_at(own_row, doubled(name)) is Missing by {
            assert(fills_at(cols, names, meant, after, name));
            lemma_stored_kinds(cols, name);
            lemma_filled_at(unsorted(row), cols, names, meant_of, name);
            lemma_unsorted_at(made, stored(after, name));
            lemma_unsorted_at(made, doubled(name));
            lemma_unsorted_at(row, stored(cols, name));
            if names.contains(name) {
                lemma_told_at(row, names, of, doubled(name));
                let i = names.index_of(name);
                assert(names[i] == name);
                assert(one(value_at(as_record(had(unsorted(row))), names[i])) == one(
                    value_at(meant_of, names[i]),
                ));
            }
        }
        assert(row_stands(meant, sem, after, own_row));
        assert forall|name: Text|
            !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
            made,
            #[trigger] doubled(name),
        ) is Missing by {
            assert(fills_at(cols, names, meant, after, name));
        }
        assert(no_other(after, made));
        if singles_hold(asked(t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(t, after, made),
                name,
            ) is List) by {
                assert(fills_at(cols, names, meant, after, name));
                if names.contains(name) {
                    let i = names.index_of(name);
                    assert(names[i] == name);
                    lemma_told_at(row, names, of, doubled(name));
                    lemma_flat_reads(made, doubled(name));
                } else {
                    assert(said_single(cols, name));
                    assert(!(read(asked(t, cols, row), name) is List));
                    lemma_flat_reads(made, stored(cols, name));
                    lemma_flat_reads(row, stored(cols, name));
                }
            }
        }
    }
}

/// The columns after such a command are as `stages` knows them, and apart.
pub(super) proof fn lemma_filled_apart(
    cols: Columns,
    names: Seq<Text>,
    meant: Columns,
    after: Columns,
)
    requires
        apart(cols),
        fills(cols, names, meant, after),
    ensures
        cols_stand(meant, after),
        apart(after),
{
    assert forall|name: Text| #[trigger] known_to(meant, name) implies known_to(after, name) by {
        assert(fills_at(cols, names, meant, after, name));
    }
    assert forall|name: Text| #[trigger] known_to(after, name) implies super::fits::named_type(
        meant,
        name,
    ) == super::fits::named_type(after, name) && said_single(meant, name) == said_single(
        after,
        name,
    ) by {
        assert(fills_at(cols, names, meant, after, name));
    }
    assert forall|name: Text| after.known.contains_key(name) implies (
    #[trigger] after.known[name]).stored == doubled(name) || own(after.known[name].stored)
        && !is_own(after.known[name].stored) by {
        assert(fills_at(cols, names, meant, after, name));
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        assert(fills_at(cols, names, meant, after, a));
        assert(fills_at(cols, names, meant, after, b));
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        lemma_doubled_one(a, b);
        assert(stored(cols, a) == stored(cols, b) ==> a == b);
    }
}

// The table of such a box ---------------------------------------------------------------------
/// Where each row gives one, the rows are these.
proof fn lemma_one_each(n: nat, f: spec_fn(int) -> Fate<Table>, g: spec_fn(int) -> Tuple)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == Ok::<Table, Stop>(seq![g(i)]),
    ensures
        each_row(n, f) == Ok::<Table, Stop>(Seq::new(n, g)),
    decreases n,
{
    if n > 0 {
        lemma_one_each((n - 1) as nat, f, g);
        assert(f(n - 1) == Ok::<Table, Stop>(seq![g(n - 1)]));
        assert(Seq::new((n - 1) as nat, g) + seq![g(n - 1)] =~= Seq::new(n, g));
    } else {
        assert(Seq::new(0, g) =~= Seq::empty());
    }
}

/// What a box that answers row by row makes of a row of its input.
pub(super) open spec fn row_answer(
    w: World,
    call: means::Opaque,
    rows: Table,
    how: BoxRows,
    names: Option<Seq<Text>>,
    at: Scope,
    values: spec_fn(Record) -> Seq<Value>,
) -> spec_fn(int) -> Fate<Table> {
    |i: int|
        said_of_one(
            reply(
                w.env,
                Ask {
                    call,
                    args: values(rows[i].row),
                    inputs: seq![rows],
                    site: at.on(i as nat, rows[i].row).site,
                },
            ),
            how is Some,
            names,
            rows[i],
        )
}

/// Row by row, a box over one table is asked with the values of its arguments.
#[verifier::spinoff_prover]
proof fn lemma_each_asked(
    w: World,
    p: means::Plan,
    at: Scope,
    rows: Table,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        p matches means::Plan::Opaque { call, inputs, rows: how, .. } && !(how is Any)
            && inputs.len() == 1 && table(w, inputs[0], at.part(0)) == Ok::<Table, Stop>(rows) && (
        forall|i: int|
            0 <= i < rows.len() ==> arguments(
                w,
                call.args,
                #[trigger] at.part(9).on(i as nat, rows[i].row),
            ) == Ok::<Seq<Value>, Stop>(values(rows[i].row))),
    ensures
        p matches means::Plan::Opaque { call, inputs, rows: how, sets } && table(w, p, at)
            == each_row(rows.len(), row_answer(w, call, rows, how, sets, at.part(9), values)),
{
    box_is(w, p, at);
    if let means::Plan::Opaque { call, inputs, rows: how, sets } = p {
        let f = |i: int|
            if 0 <= i < inputs.len() {
                table(w, inputs[i], at.part(i as nat))
            } else {
                Ok(Seq::empty())
            };
        assert(tables(w, inputs, at) == each_of(1, f)) by {
            reveal(tables);
        }
        assert(f(0) == table(w, inputs[0], at.part(0)));
        reveal_with_fuel(each_of, 2);
        assert(each_of(1, f)->Ok_0 =~= seq![rows]);
        let own = at.part(9);
        let g = |i: int|
            {
                let t = seq![rows][0][i];
                let here = own.on(i as nat, t.row);
                match arguments(w, call.args, here) {
                    Err(stop) => Err(stop),
                    Ok(args) => said_of_one(
                        reply(w.env, Ask { call, args, inputs: seq![rows], site: here.site }),
                        how is Some,
                        sets,
                        t,
                    ),
                }
            };
        assert(answered(w, call, seq![rows], how, sets, own) == each_row(rows.len(), g)) by {
            reveal(answered);
        }
        lemma_each_row_same(rows.len(), g, row_answer(w, call, rows, how, sets, own, values));
    }
}

/// Two ways to say what each row gives that agree on the rows are one.
proof fn lemma_each_row_same(n: nat, f: spec_fn(int) -> Fate<Table>, g: spec_fn(int) -> Fate<Table>)
    requires
        forall|i: int| 0 <= i < n ==> #[trigger] f(i) == g(i),
    ensures
        each_row(n, f) == each_row(n, g),
    decreases n,
{
    if n > 0 {
        lemma_each_row_same((n - 1) as nat, f, g);
        assert(f(n - 1) == g(n - 1));
    }
}

/// A box that is asked the parts of a command, row by row, makes of each row what
/// [`told_row`] says.
#[verifier::spinoff_prover]
proof fn lemma_box_remakes(
    l: Lower<'_>,
    input: Json,
    node: Json,
    name: Text,
    args: Seq<Argument>,
    parts: Seq<Given>,
    names: Seq<Text>,
    said: spec_fn(Record) -> Value,
    h: How,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        gives_parts(l, args, parts),
        gives(input, h, cols_of(l.env), series, may),
        covers_parts(input, h, cols_of(l.env), parts),
        answers_rows(h.t, cols_of(l.env), name, parts, names, said),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> stage_read(
                p,
                seq![input],
                name,
                args,
                BoxRows::Each,
                Some(names.map_values(|n: Text| doubled(n))),
            ),
    ensures
        remakes(input, node, h, told_row(names, said)),
{
    hide(singles_hold);
    hide(parts_row_ok);
    let cols = cols_of(l.env);
    let made = told_row(names, said);
    let values = |row: Record| part_values(h.t, cols, parts, row);
    let set = names.map_values(|n: Text| doubled(n));
    reveal(remakes);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] super::columns_proof::is_remade(
        p,
        w,
        at,
        input,
        made,
    ) by {
        assert(stage_read(p, seq![input], name, args, BoxRows::Each, Some(set)));
        let call = p->Opaque_call;
        let q = p->Opaque_inputs[0];
        let own = at.part(9);
        assert(says_plan(seq![input][0], q));
        assert(gives_so(q, h, w, at.part(0), cols, series, may)) by {
            reveal(gives);
        }
        let rows = table(w, q, at.part(0))->Ok_0;
        assert(singles(h.t, cols, rows));
        assert forall|i: int| 0 <= i < rows.len() implies arguments(
            w,
            call.args,
            #[trigger] own.on(i as nat, rows[i].row),
        ) == Ok::<Seq<Value>, Stop>(values(rows[i].row)) && values(rows[i].row) == values(
            unsorted(rows[i].row),
        ) by {
            let row = rows[i].row;
            assert(parts_row_ok(h.t, cols, parts, row)) by {
                reveal(covers_parts);
            }
            assert(singles_hold(asked(h.t, cols, rows[i].row)));
            lemma_part_values(l, args, call.args, parts, h, w, own.on(i as nat, row));
            assert(values(row) =~= values(unsorted(row))) by {
                reveal(parts_row_ok);
            }
        }
        lemma_each_asked(w, p, at, rows, values);
        let f = row_answer(w, call, rows, BoxRows::Each, Some(set), own, values);
        let g = |i: int| remade_tuple(made)(rows[i]);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
            seq![g(i)],
        ) by {
            let row = rows[i].row;
            let here = own.on(i as nat, row);
            let ask = Ask { call, args: values(row), inputs: seq![rows], site: here.site };
            assert(values(row) == part_values(h.t, cols, parts, unsorted(row)));
            reveal(answers_rows);
            let v = (h.t.env.boxes)(ask)->Gives_0;
            assert(reply(w.env, ask) == Reply::Gives(v)) by {
                reveal(reply);
            }
            assert(added(v, Some(set)) =~= told_columns(names, as_record(said(unsorted(row)))));
            reveal(said_of_one);
        }
        lemma_one_each(rows.len(), f, g);
        assert(Seq::new(rows.len(), g) =~= rows.map_values(remade_tuple(made)));
        assert(table(w, p, at) == match table(w, q, at.part(0)) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
        });
    }
}

/// What is said of the rows of a plan is said where the session has more plans.
pub(super) proof fn lemma_parts_more(j: Json, h: How, more: How, cols: Columns, parts: Seq<Given>)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
    ensures
        tidy(j, h, cols) ==> tidy(j, more, cols),
        covers_parts(j, h, cols, parts) ==> covers_parts(j, more, cols, parts),
{
    reveal(tidy);
    reveal(covers_parts);
    assert forall|w: World| #[trigger] is_read(more, w) implies is_read(h, w) by {
        lemma_read_more(h, more, w);
    }
}

/// A box that is asked the parts of a command, row by row, gives what the command gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_told(
    l: Lower<'_>,
    input: Json,
    node: Json,
    name: Text,
    args: Seq<Argument>,
    parts: Seq<Given>,
    names: Seq<Text>,
    said: spec_fn(Record) -> Value,
    step: spec_fn(Flow, Flow) -> bool,
    h: How,
    more: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives_parts(l, args, parts),
        gives(input, h, cols_of(l.env), series, turned(by, may)),
        tidy(input, h, cols_of(l.env)),
        named_turns(by),
        covers_parts(input, h, cols_of(l.env), parts),
        answers_rows(h.t, cols_of(l.env), name, parts, names, said),
        forall|before: Flow, after: Flow| #[trigger]
            step(before, after) == columns_command(said, Some(names), before, after) || before.cols
                != cols_of(l.env),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> stage_read(
                p,
                seq![input],
                name,
                args,
                BoxRows::Each,
                Some(names.map_values(|n: Text| doubled(n))),
            ),
    ensures
        gives(
            node,
            more,
            filled_columns(cols_of(l.env), names),
            series,
            turned(by, then(may, standing(step))),
        ),
        tidy(node, more, filled_columns(cols_of(l.env), names)),
{
    let cols = cols_of(l.env);
    let (meant, after) = (with_unknown(cols, names), filled_columns(cols, names));
    lemma_gives_more(input, h, more, cols, series, turned(by, may));
    lemma_parts_more(input, h, more, cols, parts);
    lemma_box_remakes(
        l,
        input,
        node,
        name,
        args,
        parts,
        names,
        said,
        more,
        series,
        turned(by, may),
    );
    assert(says_same(names, said, said)) by {
        reveal(answers_rows);
    }
    assert(fills(cols, names, meant, after)) by {
        assert forall|name: Text| #[trigger] fills_at(cols, names, meant, after, name) by {
            lemma_filled_columns(cols, names, name);
        }
    }
    assert forall|row: Record| #[trigger] singles_kept(h.t, cols, names, after, said, row) by {
        assert forall|i: int|
            0 <= i < names.len() implies !after.known[#[trigger] names[i]].single by {
            lemma_filled_columns(cols, names, names[i]);
        }
    }
    assert forall|before: Flow, out: Flow|
        before.cols == cols && columns_filled(
            said,
            names,
            meant,
            before,
            out,
        ) implies #[trigger] step(before, out) by {
        assert(step(before, out) == columns_command(said, Some(names), before, out) || before.cols
            != cols_of(l.env));
        let set = Some(names);
        assert(out.rows =~= before.rows.map_values(
            |r: Tuple|
                of_events(
                    r,
                    match set {
                        Some(names) => filled(r.row, before.cols, names, as_record(said(r.row))),
                        None => over(r.row, as_record(said(r.row))),
                    },
                ),
        ));
    }
    lemma_gives_filled(
        input,
        node,
        names,
        cols,
        meant,
        after,
        said,
        said,
        step,
        more,
        series,
        by,
        may,
    );
}

/// Each row with the columns that a command sets, known so.
pub(super) open spec fn columns_filled(
    said: spec_fn(Record) -> Value,
    names: Seq<Text>,
    meant: Columns,
    before: Flow,
    after: Flow,
) -> bool {
    &&& after.cols == meant
    &&& after.series == before.series
    &&& after.rows == before.rows.map_values(
        |r: Tuple| of_events(r, filled(r.row, before.cols, names, as_record(said(r.row)))),
    )
}

/// A plan that gives each row the columns of a command, under their own names, gives what
/// the command gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_filled(
    input: Json,
    node: Json,
    names: Seq<Text>,
    cols: Columns,
    meant: Columns,
    after: Columns,
    said: spec_fn(Record) -> Value,
    had: spec_fn(Record) -> Value,
    step: spec_fn(Flow, Flow) -> bool,
    h: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        named_turns(by),
        remakes(input, node, h, told_row(names, had)),
        fills(cols, names, meant, after),
        says_same(names, said, had),
        forall|row: Record| #[trigger] singles_kept(h.t, cols, names, after, had, row),
        forall|before: Flow, out: Flow|
            before.cols == cols && columns_filled(said, names, meant, before, out)
                ==> #[trigger] step(before, out),
    ensures
        gives(node, h, after, series, turned(by, then(may, standing(step)))),
        tidy(node, h, after),
{
    let made = told_row(names, had);
    let sem = |r: Record| filled(r, cols, names, as_record(said(r)));
    assert(apart(cols)) by {
        reveal(tidy);
    }
    lemma_filled_apart(cols, names, meant, after);
    assert forall|row: Record| true implies #[trigger] row_moves(
        h.t,
        by,
        cols,
        meant,
        after,
        sem,
        made,
        row,
    ) by {
        assert(singles_kept(h.t, cols, names, after, had, row));
        lemma_told_row(h.t, by, cols, names, meant, after, said, had, row);
    }
    assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
        after,
        made(row),
    ) by {
        assert(singles_kept(h.t, cols, names, after, had, row));
        lemma_told_row(h.t, by, cols, names, meant, after, said, had, row);
    }
    lemma_tidy_remade(input, node, made, h, cols, after);
    assert forall|rows: Table| #[trigger]
        step(
            Flow { cols, rows, series },
            Flow { cols: meant, rows: super::columns_proof::each_meant(sem, rows), series },
        ) by {
        let before = Flow { cols, rows, series };
        let out = Flow { cols: meant, rows: super::columns_proof::each_meant(sem, rows), series };
        assert(out.rows =~= before.rows.map_values(
            |r: Tuple| of_events(r, filled(r.row, before.cols, names, as_record(said(r.row)))),
        ));
        assert(columns_filled(said, names, meant, before, out));
    }
    lemma_gives_remade(input, node, made, h, cols, meant, after, series, by, sem, step, may);
}

// SAMPLE --------------------------------------------------------------------------------------
/// **The premise on the engine** for a command that leaves rows out: a box of this name
/// answers. Which rows it leaves is the engine's.
#[verifier::opaque]
pub(super) open spec fn answers_some(t: Told, name: Text) -> bool {
    forall|q: Ask| q.call.name == name ==> !(#[trigger] (t.env.boxes)(q) matches Reply::Fails(_))
}

/// `SAMPLE`, as `stages` says it.
pub(super) open spec fn sample_step() -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| sample_command(before, after)
}

/// Where each row stays or goes, the rows are those at these places.
proof fn lemma_some_stay(rows: Table, f: spec_fn(int) -> Fate<Table>, n: nat) -> (places: Seq<int>)
    requires
        n <= rows.len(),
        forall|i: int|
            0 <= i < n ==> #[trigger] f(i) == Ok::<Table, Stop>(Seq::empty()) || f(i) == Ok::<
                Table,
                Stop,
            >(seq![rows[i]]),
    ensures
        each_row(n, f) matches Ok(out) && picks(rows, out, places),
        forall|k: int| 0 <= k < places.len() ==> #[trigger] places[k] < n,
    decreases n,
{
    if n == 0 {
        Seq::empty()
    } else {
        let had = lemma_some_stay(rows, f, (n - 1) as nat);
        let done = each_row((n - 1) as nat, f)->Ok_0;
        assert(f(n - 1) is Ok);
        if f(n - 1) == Ok::<Table, Stop>(seq![rows[n - 1]]) {
            let places = had.push(n - 1);
            assert(done + seq![rows[n - 1]] =~= done.push(rows[n - 1]));
            places
        } else {
            assert(done + Seq::empty() =~= done);
            had
        }
    }
}

/// Some rows in an order their keys allow are some of the rows in any order.
proof fn lemma_picked_turned(
    rows: Table,
    out: Table,
    places: Seq<int>,
    all: Seq<int>,
    found: Seq<int>,
) -> (whence: Seq<int>)
    requires
        picks(rows, out, places),
        opentide_semantics::env::is_order(all, rows.len()),
        opentide_semantics::env::is_order(found, out.len()),
    ensures
        picks(in_turn(rows, all), in_turn(out, found), whence),
{
    super::chained_proof::lemma_order_all(all, rows.len());
    let whence = Seq::new(found.len(), |k: int| all.index_of(places[found[k]]));
    assert forall|k: int| 0 <= k < whence.len() implies 0 <= #[trigger] whence[k] < rows.len()
        && all[whence[k]] == places[found[k]] by {
        assert(0 <= found[k] < out.len());
        assert(all.contains(places[found[k]]));
    }
    assert forall|a: int, b: int| 0 <= a < b < whence.len() implies whence[a] != whence[b] by {
        assert(found[a] != found[b]);
        assert(places[found[a]] != places[found[b]]);
        assert(all[whence[a]] == places[found[a]] && all[whence[b]] == places[found[b]]);
    }
    assert forall|k: int| 0 <= k < whence.len() implies #[trigger] in_turn(out, found)[k]
        == in_turn(rows, all)[whence[k]] by {
        assert(out[found[k]] == rows[places[found[k]]]);
        assert(all[whence[k]] == places[found[k]]);
    }
    whence
}

/// A box that may leave rows out gives what `SAMPLE` gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_sample(
    l: Lower<'_>,
    input: Json,
    node: Json,
    name: Text,
    args: Seq<Argument>,
    parts: Seq<Given>,
    h: How,
    more: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        l.aggs is None,
        h.t.text == l.text@,
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        gives_parts(l, args, parts),
        gives(input, h, cols_of(l.env), series, turned(by, may)),
        covers_parts(input, h, cols_of(l.env), parts),
        answers_some(h.t, name),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> stage_read(
                p,
                seq![input],
                name,
                args,
                BoxRows::Some,
                Some(Seq::empty()),
            ),
    ensures
        gives(node, more, cols_of(l.env), series, turned(by, then(may, sample_step()))),
        tidy(input, h, cols_of(l.env)) ==> tidy(node, more, cols_of(l.env)),
{
    hide(singles_hold);
    hide(parts_row_ok);
    hide(tidy_row);
    let cols = cols_of(l.env);
    lemma_gives_more(input, h, more, cols, series, turned(by, may));
    lemma_parts_more(input, h, more, cols, parts);
    let values = |row: Record| part_values(h.t, cols, parts, row);
    let next = then(may, sample_step());
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(more, w) implies #[trigger] gives_so(
        p,
        more,
        w,
        at,
        cols,
        series,
        turned(by, next),
    ) && (tidy(input, h, cols) ==> forall|i: int|
        0 <= i < table(w, p, at)->Ok_0.len() ==> tidy_row(
            cols,
            (#[trigger] table(w, p, at)->Ok_0[i]).row,
        )) by {
        assert(stage_read(p, seq![input], name, args, BoxRows::Some, Some(Seq::empty())));
        let call = p->Opaque_call;
        let q = p->Opaque_inputs[0];
        let own = at.part(9);
        assert(says_plan(seq![input][0], q));
        assert(gives_so(q, more, w, at.part(0), cols, series, turned(by, may))) by {
            reveal(gives);
        }
        let rows = table(w, q, at.part(0))->Ok_0;
        assert forall|i: int| 0 <= i < rows.len() implies arguments(
            w,
            call.args,
            #[trigger] own.on(i as nat, rows[i].row),
        ) == Ok::<Seq<Value>, Stop>(values(rows[i].row)) by {
            assert(parts_row_ok(h.t, cols, parts, rows[i].row)) by {
                reveal(covers_parts);
            }
            assert(singles_hold(asked(h.t, cols, rows[i].row)));
            lemma_part_values(l, args, call.args, parts, more, w, own.on(i as nat, rows[i].row));
        }
        lemma_each_asked(w, p, at, rows, values);
        let none: Seq<Text> = Seq::empty();
        let f = row_answer(w, call, rows, BoxRows::Some, Some(none), own, values);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] f(i) == Ok::<Table, Stop>(
            Seq::empty(),
        ) || f(i) == Ok::<Table, Stop>(seq![rows[i]]) by {
            let site = own.on(i as nat, rows[i].row).site;
            let ask = Ask { call, args: values(rows[i].row), inputs: seq![rows], site };
            reveal(answers_some);
            assert(!((h.t.env.boxes)(ask) matches Reply::Fails(_)));
            reveal(reply);
            reveal(said_of_one);
            let v = (h.t.env.boxes)(ask)->Gives_0;
            assert(added(v, Some(none)) =~= Seq::empty());
            assert(over(rows[i].row, Seq::empty()) == rows[i].row);
        }
        let places = lemma_some_stay(rows, f, rows.len());
        let out = table(w, p, at)->Ok_0;
        assert(picks(rows, out, places));
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, cols, (#[trigger] out[k]).row),
        ) && (tidy(input, h, cols) ==> tidy_row(cols, out[k].row)) by {
            assert(out[k] == rows[places[k]]);
            assert(singles_hold(asked(h.t, cols, rows[places[k]].row)));
            reveal(tidy);
        }
        let all = super::chained_proof::lemma_some_order(by, rows);
        let before = Flow { cols, rows: in_turn(rows, all), series };
        assert(before == Flow { rows: in_turn(rows, all), ..Flow { cols, rows, series } });
        assert(may(before));
        let after = Flow { cols, rows: out, series };
        assert forall|found: Seq<int>| #[trigger] allowed(by, out, found) implies next(
            Flow { rows: in_turn(out, found), ..after },
        ) by {
            let whence = lemma_picked_turned(rows, out, places, all, found);
            let last = Flow { rows: in_turn(out, found), ..after };
            assert(picks(before.rows, last.rows, whence));
            assert(sample_command(before, last));
            assert(sample_step()(before, last));
        }
        assert(turned(by, next)(after));
    }
    reveal(gives);
    if tidy(input, h, cols) {
        reveal(tidy);
        assert forall|p: means::Plan, w: World, at: Scope|
            #![trigger table(w, p, at)]
            says_plan(node, p) && is_read(more, w) implies (table(w, p, at) matches Ok(rows)
            ==> forall|i: int|
            0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row)) by {
            assert(gives_so(p, more, w, at, cols, series, turned(by, next)));
        }
    }
}

// What the commands are -------------------------------------------------------------------------
/// What `stages` is told of a command on a row.
pub(super) open spec fn told_of(t: Told, cols: Columns, at: ByteSpan, of: Other) -> spec_fn(
    Record,
) -> Value {
    |r: Record| of_one_row(t, cols, of.name@, at, of.parts@, r)
}

/// A command that sets columns, such as `DISSECT` or `ENRICH`, as `stages` says it.
pub(super) open spec fn other_step(t: Told, at: ByteSpan, of: Other) -> spec_fn(
    Flow,
    Flow,
) -> bool {
    |before: Flow, after: Flow|
        columns_command(told_of(t, before.cols, at, of), set_names(of.sets), before, after)
}

/// Whether a command is one that sets columns the query names, row by row.
pub(super) open spec fn sets_columns(of: Other) -> bool {
    &&& of.kind is Dissect || of.kind is Enrich || of.kind is IpLocation || of.kind is UriParts
        || of.kind is RegisteredDomain || of.kind is UserAgent
    &&& of.sets is Some
    &&& readable(of.parts@)
}

/// What a `GROK` that the engine reads is asked with.
pub(super) open spec fn grok_parts(of: Grok) -> Seq<Given> {
    seq![
        if of.is_value {
            Given::Value(of.of)
        } else {
            Given::Text(of.of.outer)
        },
        Given::Value(of.pattern),
    ]
}

/// What `stages` is told of a `GROK` on a row.
pub(super) open spec fn grok_told(t: Told, cols: Columns, at: ByteSpan, of: Grok) -> spec_fn(
    Record,
) -> Value {
    |r: Record|
        ask(
            t,
            "GROK"@,
            seq![
                text_at(t, at),
                if of.is_value {
                    on(t, cols, r, of.of)
                } else {
                    text_at(t, of.of.at)
                },
            ],
        )
}

/// `GROK`, as `stages` says it.
pub(super) open spec fn grok_step(t: Told, at: ByteSpan, of: Grok) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        columns_command(grok_told(t, before.cols, at, of), set_names(of.sets), before, after)
}

/// What the lowering knows of the columns after a command that is not read.
pub(super) open spec fn nothing_known() -> Columns {
    Columns { known: Map::empty(), open: true, ecs: false, clock: false }
}

/// What is asked of a command's input and of the engine.
pub(super) open spec fn is_told(
    l: Lower<'_>,
    input: Json,
    h: How,
    name: Text,
    parts: Seq<Given>,
    names: Seq<Text>,
    said: spec_fn(Record) -> Value,
) -> bool {
    &&& h.t.text == l.text@
    &&& h.named == l.s.named()
    &&& tidy(input, h, cols_of(l.env))
    &&& covers_parts(input, h, cols_of(l.env), parts)
    &&& answers_rows(h.t, cols_of(l.env), name, parts, names, said)
}

} // verus!
