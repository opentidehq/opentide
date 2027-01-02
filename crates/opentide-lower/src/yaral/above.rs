//! What is asked of each joined row above the joins (`row_keys::reads_match`), from what is asked
//! of each input's own rows ([`lemma_above_fits`]).
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, column, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::by_window::{all_panes, one_pane};
#[cfg(verus_keep_ghost)]
use super::carried::is_carried;
#[cfg(verus_keep_ghost)]
use super::carried::{above, carried_row};
#[cfg(verus_keep_ghost)]
use super::entire::own_in;
#[cfg(verus_keep_ghost)]
use super::fed::{Fed, input_right};
#[cfg(verus_keep_ghost)]
use super::fits::{
    carried_name, fits, fits_groups, fits_own, fits_paths, fits_stages, fits_tables,
    fits_variables, has, has_own, input_of, lemma_input_named, path_fits, path_value,
    placeholder_column, placeholder_input, read_term, result_column, stage_fits,
};
#[cfg(verus_keep_ghost)]
use super::gathering::{
    all_of, gathers_fields, group_column, group_fits, group_ready, path_at, path_ready,
};
#[cfg(verus_keep_ghost)]
use super::handing::lemma_seen_own;
#[cfg(verus_keep_ghost)]
use super::joint::of_placeholder;
#[cfg(verus_keep_ghost)]
use super::joint::{has_all, lemma_joint_rows, named_apart, row_of_pick, rows_apart};
#[cfg(verus_keep_ghost)]
use super::linked::{Chained, inputs_at};
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    column_value, field_value, looked, or_zero, reached, record, repeats, root_of, rootless, seen,
    start, steps_of, typed_after, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{group, group_values};
#[cfg(verus_keep_ghost)]
use super::meaning::held;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::Member;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::events::{Bound, Ctx as Pages, Picks, asked_of};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::groups::Span;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::reads::variables;
#[cfg(verus_keep_ghost)]
use super::members::member_of;
#[cfg(verus_keep_ghost)]
use super::ordinary::{Made, cols_of, only, own_ask, row_at, rows_fit, var_of};
#[cfg(verus_keep_ghost)]
use super::own_rows::{lemma_found, lemma_one_once};
#[cfg(verus_keep_ghost)]
use super::paired::joint;
#[cfg(verus_keep_ghost)]
use super::read_rows::{bare_row, row_is};
#[cfg(verus_keep_ghost)]
use super::row_keys::is_of;
#[cfg(verus_keep_ghost)]
use super::sifted::pairs_with;
#[cfg(verus_keep_ghost)]
use super::spans::Lie;
#[cfg(verus_keep_ghost)]
use super::windowed::{paned_in_some, paned_row, under_window};
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Tuple;
#[cfg(verus_keep_ghost)]
use opentide_semantics::kept_columns::lemma_with;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_field;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{below, holds, value_at};
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Path as WrittenPath};

verus! {

/// What is asked of one input's event is what is asked of the joined events, of that input's
/// variable `v`: they differ only in what the other variables are, and in the placeholders.
pub(super) open spec fn asks_own(own: Asked, q: Asked, v: Text) -> bool {
    &&& own == (Asked { of: own.of, held: own.held, typed: own.typed, ..q })
    &&& seen(own, v) == seen(q, v)
}

/// Whether an input's own columns are none of the placeholders' and the windows'.
pub(super) open spec fn own_columns(l: Lowering, i: int) -> bool {
    forall|name: Text| #[trigger]
        has(l.inputs@[i], name) ==> !of_placeholder(name) && !of_window(name)
}

/// The row of input `i` fits what is asked of its event.
pub(super) open spec fn input_fits(
    l: Lowering,
    q: Asked,
    own: Asked,
    w: World,
    here: Scope,
    at: Scope,
    i: int,
) -> bool {
    &&& asks_own(own, q, l.inputs@[i].var@)
    &&& fits(l, Ctx::Below(i as usize), own, w, at)
    &&& !(l.inputs@[i].source is Stage)
    &&& own_columns(l, i)
}

/// Whether a name may be that of a window's column, or one read below such a column.
pub(super) open spec fn of_window(name: Text) -> bool {
    "$w"@.is_prefix_of(name)
}

/// The joined row has under each input's names what the input's row has.
pub(super) open spec fn carries_inputs(
    l: Lowering,
    here: Scope,
    rows: spec_fn(int) -> Scope,
) -> bool {
    forall|i: int, name: Text|
        #![trigger carried_name(l, i, name), is_carried(l.inputs@[i], name)]
        0 <= i < l.inputs@.len() && is_carried(l.inputs@[i], name) && !of_placeholder(name)
            && !of_window(name) ==> one(column(Value::Map(here.row), carried_name(l, i, name)))
            == one(column(Value::Map(rows(i).row), name))
}

/// A column that the joined row has under another name.
proof fn lemma_gives_above(w: World, x: Text, y: Text, at: Scope, here: Scope, v: Value)
    requires
        gives(w, means::Term::Field(x, None), at, v),
        one(column(Value::Map(here.row), y)) == one(column(Value::Map(at.row), x)),
    ensures
        gives(w, means::Term::Field(y, None), here, v),
{
    reveal(gives);
    broadcast use lemma_field;

    assert(alike(at, at));
    assert(opentide_semantics::meaning::term(w, means::Term::Field(x, None), at) matches Ok(u) && u
        == v);
    lemma_plain_gives(w, means::Term::Field(y, None), here, v);
}

/// So for a column of an input, read below its join and above them all.
proof fn lemma_input_column(
    l: Lowering,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
    i: int,
    name: Text,
    v: Value,
)
    requires
        0 <= i < l.inputs@.len(),
        carries_inputs(l, here, rows),
        is_carried(l.inputs@[i], name),
        !of_placeholder(name),
        !of_window(name),
        gives(w, read_term(l, i, name, Ctx::Below(i as usize)), rows(i), v),
    ensures
        gives(w, read_term(l, i, name, Ctx::Above), here, v),
{
    assert(one(column(Value::Map(here.row), carried_name(l, i, name))) == one(
        column(Value::Map(rows(i).row), name),
    ));
    lemma_gives_above(w, name, carried_name(l, i, name), rows(i), here, v);
}

/// Each input fits.
pub(super) open spec fn inputs_fit(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
) -> bool {
    &&& l.inputs@.len() > 0
    &&& forall|i: int|
        0 <= i < l.inputs@.len() ==> #[trigger] input_fits(l, q, owns(i), w, here, rows(i), i)
}

/// The paths.
proof fn lemma_above_paths(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
        carries_inputs(l, here, rows),
    ensures
        fits_paths(l, Ctx::Above, q, w, here),
{
    assert forall|path: WrittenPath, all: bool| #[trigger]
        path_fits(l, Ctx::Above, q, w, here, path, all) by {
        lemma_input_named(l, path.of@);
        if let Some((i, steps)) = super::fits::located(l, path) {
            assert(input_of(l, path.of@) == Some(i));
            let (own, at) = (owns(i), rows(i));
            assert(input_fits(l, q, own, w, here, rows(i), i));
            assert(l.inputs.len() == l.inputs@.len());
            assert(path_fits(l, Ctx::Below(i as usize), own, w, at, path, all));
            assert(field_value(own, path) == field_value(q, path));
            lemma_same_whole(own, q, path);
            assert(path_value(own, path, all, steps) == path_value(q, path, all, steps));
            let name = super::spelled::read_name(steps, all);
            if super::fits::plain(l, path) && has(l.inputs@[i], name) && !(
            super::fits::names_itself(l.inputs@[i].source) && super::spelled::own_name(
                super::spelled::written_as(steps),
            ) is Some) {
                lemma_input_column(l, w, here, rows, i, name, path_value(q, path, all, steps));
            }
        }
    }
}

/// No input is a stage's.
proof fn lemma_above_stages(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
    ensures
        fits_stages(l, Ctx::Above, q, w, here),
{
    assert forall|path: WrittenPath| #[trigger] stage_fits(l, Ctx::Above, q, w, here, path) by {
        lemma_input_named(l, path.of@);
        if let Some((i, steps)) = super::fits::located(l, path) {
            assert(input_of(l, path.of@) == Some(i));
            assert(input_fits(l, q, owns(i), w, here, rows(i), i));
        }
    }
}

/// The data tables' columns.
proof fn lemma_above_tables(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
        carries_inputs(l, here, rows),
    ensures
        fits_tables(l, Ctx::Above, q, w, here),
{
    assert forall|table: Text, name: Text|
        #![trigger column_value(q, table, name)]
        input_of(l, "%"@ + table) matches Some(i) ==> super::fits::stands_here(l, Ctx::Above, q, i)
            ==> has(l.inputs@[i], name) ==> gives(
            w,
            read_term(l, i, name, Ctx::Above),
            here,
            column_value(q, table, name),
        ) by {
        let v = "%"@ + table;
        lemma_input_named(l, v);
        if let Some(i) = input_of(l, v) {
            if has(l.inputs@[i], name) {
                let (own, at) = (owns(i), rows(i));
                assert(input_fits(l, q, own, w, here, rows(i), i));
                assert(l.inputs.len() == l.inputs@.len());
                reveal_strlit("%");
                assert(seq!['%'] + table =~= v);
                assert(column_value(own, table, name) == column_value(q, table, name));
                assert(super::fits::stands_here(l, Ctx::Below(i as usize), own, i));
                lemma_input_column(l, w, here, rows, i, name, column_value(q, table, name));
            }
        }
    }
}

/// The id and the time of each event.
proof fn lemma_above_own(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
        carries_inputs(l, here, rows),
    ensures
        fits_own(l, Ctx::Above, q, w, here),
{
    assert forall|i: int, name: Text|
        #![trigger read_term(l, i, name, Ctx::Above)]
        0 <= i < l.inputs@.len() && super::fits::stands_here(l, Ctx::Above, q, i) && has_own(
            l.inputs@[i].source,
        ) && (name == "$id"@ || name == "$time"@) implies gives(
        w,
        read_term(l, i, name, Ctx::Above),
        here,
        looked(record(seen(q, l.inputs@[i].var@)), name),
    ) by {
        let (own, at) = (owns(i), rows(i));
        assert(input_fits(l, q, own, w, here, rows(i), i));
        assert(l.inputs.len() == l.inputs@.len());
        assert(super::fits::stands_here(l, Ctx::Below(i as usize), own, i));
        assert(read_term(l, i, name, Ctx::Below(i as usize)) == means::Term::Field(name, None));
        reveal_strlit("$ph.");
        reveal_strlit("$id");
        reveal_strlit("$time");
        assert(!of_placeholder(name)) by {
            if of_placeholder(name) {
                assert(name.subrange(0, 4) =~= "$ph."@);
                assert(name[1] == "$ph."@[1]);
            }
        }
        assert(!of_window(name)) by {
            reveal_strlit("$w");
            if of_window(name) {
                assert(name.subrange(0, 2) =~= "$w"@);
                assert(name[1] == "$w"@[1]);
            }
        }
        lemma_input_column(
            l,
            w,
            here,
            rows,
            i,
            name,
            looked(record(seen(q, l.inputs@[i].var@)), name),
        );
    }
}

/// A list of the original event is the same in one environment.
proof fn lemma_same_whole(a: Asked, b: Asked, path: WrittenPath)
    requires
        a.env == b.env,
        seen(a, path.of@) == seen(b, path.of@),
    ensures
        whole(a, path) == whole(b, path),
{
    let of = seen(a, path.of@);
    let steps = steps_of(path);
    let root = root_of(of.from, steps);
    let under = rootless(steps);
    let typed = typed_after(start(root), under);
    let found = reached(start(root), record(of), Seq::empty(), under);
    assert(Seq::new(found.len(), |i: int| listed(or_zero(a, typed, found[i]))) =~= Seq::new(
        found.len(),
        |i: int| listed(or_zero(b, typed, found[i])),
    ));
}

/// So is whether a path of a `group` is ready.
proof fn lemma_same_ready(l: Lowering, a: Asked, b: Asked, path: WrittenPath)
    requires
        a.env == b.env,
        seen(a, path.of@) == seen(b, path.of@),
        path_ready(l, b, path),
    ensures
        path_ready(l, a, path),
{
    let of = seen(a, path.of@);
    let steps = steps_of(path);
    let root = root_of(of.from, steps);
    let typed = typed_after(start(root), steps);
    let found = reached(start(root), record(of), Seq::empty(), steps);
    assert forall|v: Value| #[trigger] or_zero(a, typed, v) == or_zero(b, typed, v) by {}
    assert forall|i: int| 0 <= i < found.len() implies !((#[trigger] found[i]) is List) && (
    if repeats(start(root), steps) {
        !(found[i] is Missing)
    } else {
        !(or_zero(a, typed, found[i]) is Missing)
    }) by {
        assert(or_zero(a, typed, found[i]) == or_zero(b, typed, found[i]));
    }
}

/// A `group` that is ready above the joins is ready below that of its input, with one value.
proof fn lemma_own_group(l: Lowering, q: Asked, own: Asked, call: Call, i: int)
    requires
        gathers_fields(call),
        group_ready(l, Ctx::Above, q, call),
        input_of(l, Seq::empty()) == Some(i),
        0 <= i < l.inputs.len(),
        asks_own(own, q, Seq::empty()),
    ensures
        group_ready(l, Ctx::Below(i as usize), own, call),
        group(own, call) == group(q, call),
{
    assert forall|k: int| 0 <= k < call.args@.len() implies path_ready(
        l,
        own,
        #[trigger] path_at(call, k),
    ) && whole(own, path_at(call, k)) == whole(q, path_at(call, k)) by {
        let path = path_at(call, k);
        assert(call.args@[k].name is None);
        assert(path.of@ =~= Seq::<char>::empty());
        assert(path_ready(l, q, path));
        lemma_same_ready(l, own, q, path);
        lemma_same_whole(own, q, path);
    }
    assert(all_of(own, call) =~= all_of(q, call)) by {
        assert(Seq::new(call.args@.len(), |k: int| whole(own, path_at(call, k))) =~= Seq::new(
            call.args@.len(),
            |k: int| whole(q, path_at(call, k)),
        ));
    }
    let lists = |of: Asked|
        Seq::new(
            call.args@.len(),
            |k: int|
                match call.args@[k].value {
                    Some(part) => match part.is {
                        opentide_yaral::reading::Kind::Field(path) => whole(of, path),
                        _ => Seq::empty(),
                    },
                    None => Seq::empty(),
                },
        );
    assert(lists(own) =~= lists(q)) by {
        assert forall|k: int| 0 <= k < call.args@.len() implies #[trigger] lists(own)[k] == lists(
            q,
        )[k] by {
            assert(call.args@[k].name is None);
            assert(whole(own, path_at(call, k)) == whole(q, path_at(call, k)));
        }
    }
    assert(group_values(own, call) == group_values(q, call));
}

/// The columns of `group`.
proof fn lemma_above_groups(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
        carries_inputs(l, here, rows),
    ensures
        fits_groups(l, Ctx::Above, q, w, here),
{
    assert forall|call: Call| #[trigger] group_fits(l, Ctx::Above, q, w, here, call) by {
        if gathers_fields(call) && group_ready(l, Ctx::Above, q, call) {
            lemma_input_named(l, Seq::empty());
            let i = input_of(l, Seq::empty())->0;
            let (own, at) = (owns(i), rows(i));
            assert(input_fits(l, q, own, w, here, rows(i), i));
            assert(l.inputs.len() == l.inputs@.len());
            let name = group_column(l, call);
            if has(l.inputs@[i], name) {
                lemma_own_group(l, q, own, call, i);
                assert(group_fits(l, Ctx::Below(i as usize), own, w, at, call));
                lemma_input_column(l, w, here, rows, i, name, group(q, call));
            }
        }
    }
}

/// What the placeholders hold is in their columns, and no variable is read as a result's yet.
pub(super) open spec fn placeholders_there(l: Lowering, q: Asked, w: World, here: Scope) -> bool {
    &&& forall|name: Text| !#[trigger] result_column(l, name, Ctx::Above)
    &&& forall|name: Text| #[trigger]
        placeholder_column(l, name, Ctx::Above) ==> gives(
            w,
            read_term(
                l,
                placeholder_input(l.placeholders.at(name)->0, Ctx::Above),
                "$ph."@ + name,
                Ctx::Above,
            ),
            here,
            held(q, name),
        )
}

/// The whole of it.
pub(super) proof fn lemma_above_fits(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Scope,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
        carries_inputs(l, here, rows),
        placeholders_there(l, q, w, here),
        !q.grouped,
    ensures
        fits(l, Ctx::Above, q, w, here),
{
    lemma_above_paths(l, q, owns, w, here, rows);
    lemma_above_stages(l, q, owns, w, here, rows);
    lemma_above_tables(l, q, owns, w, here, rows);
    lemma_above_own(l, q, owns, w, here, rows);
    lemma_above_groups(l, q, owns, w, here, rows);
    assert(fits_variables(l, Ctx::Above, q, w, here));
    assert(input_fits(l, q, owns(0), w, here, rows(0), 0));
    assert forall|i: int| 0 <= i < l.inputs@.len() implies super::fits::comes_from(
        (#[trigger] l.inputs@[i]).source,
        seen(q, l.inputs@[i].var@).from,
    ) by {
        assert(input_fits(l, q, owns(i), w, here, rows(i), i));
    }
}

/// What the joins are given of the inputs: one for each place among the joins, each with rows
/// that fit what is asked of their events (`ruled::inputs_stored`).
pub(super) open spec fn inputs_given(
    m: Made,
    ctx: Pages,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
) -> bool {
    let len = m.l.inputs@.len();
    &&& len > 1
    &&& chain.len() == len
    &&& vars.len() == len
    &&& feds.len() == len
    &&& vars.no_duplicates()
    &&& forall|a: int| 0 <= a < len ==> (#[trigger] chain[a]).0 < len
    &&& forall|a: int, b: int|
        0 <= a < len && 0 <= b < len && a != b ==> (#[trigger] chain[a]).0 != (
        #[trigger] chain[b]).0
    &&& forall|a: int| 0 <= a < len ==> #[trigger] place_given(m, ctx, chain, vars, feds, w, a)
}

/// The same of one place.
pub(super) open spec fn place_given(
    m: Made,
    ctx: Pages,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    a: int,
) -> bool {
    let (i, r) = (chain[a].0 as int, feds[a].reads);
    &&& vars[a] == m.l.inputs@[i].var@
    &&& var_of(m, i) == vars[a]
    &&& r.input == m.l.inputs@[i]
    &&& r.world == w
    &&& input_right(ctx, vars[a], r)
    &&& rows_fit(m, ctx, i, r)
    &&& own_columns(m.l, i)
}

/// A row that a join takes of the input at a place is a row of that input, as its columns say.
pub(super) open spec fn taken(feds: Seq<Fed>, own: spec_fn(int, Tuple, Bound) -> bool) -> bool {
    forall|a: int, u: Tuple, b: Bound| #[trigger]
        own(a, u, b) ==> exists|low: Tuple, under: Record|
            #![trigger row_is(feds[a].reads, low, b), carried_row(feds[a].reads.input, feds[a].names, under, u.row)]
            row_is(feds[a].reads, low, b) && carried_row(
                feds[a].reads.input,
                feds[a].names,
                under,
                u.row,
            ) && forall|name: Text|
                !of_placeholder(name) && !of_window(name) ==> #[trigger] column(
                    Value::Map(under),
                    name,
                ) == column(Value::Map(low.row), name)
}

/// Whether some row of the input at a place, with its scope, fits and is carried.
spec fn fitted(
    m: Made,
    ctx: Pages,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    t: Tuple,
    p: Picks,
    chain: Chained,
    a: int,
    at: Scope,
) -> bool {
    let i = chain[a].0 as int;
    &&& fits(
        m.l,
        Ctx::Below(i as usize),
        own_ask(ctx, vars[a], p[vars[a]], cols_of(m, i), feds[a].reads.bound.len() as int),
        w,
        at,
    )
    &&& forall|name: Text|
        #![trigger is_carried(m.l.inputs@[i], name)]
        is_carried(m.l.inputs@[i], name) && !of_placeholder(name) && !of_window(name) ==> one(
            column(Value::Map(t.row), above(m.l.inputs@[i], name)),
        ) == one(column(Value::Map(at.row), name))
}

/// So there is one, in a row of the joins.
proof fn lemma_fitted(
    m: Made,
    ctx: Pages,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    w: World,
    own: spec_fn(int, Tuple, Bound) -> bool,
    t: Tuple,
    p: Picks,
    rows: Seq<Tuple>,
    a: int,
)
    requires
        0 <= a < feds.len(),
        place_given(m, ctx, chain, vars, feds, w, a),
        taken(feds, own),
        0 <= chain[a].0 < m.l.inputs.len(),
        chain.len() == rows.len(),
        a < rows.len(),
        has_all(inputs_at(m.l, chain), rows, t),
        own(a, rows[a], p[vars[a]]),
    ensures
        exists|at: Scope| fitted(m, ctx, vars, feds, w, t, p, chain, a, at),
{
    let (i, r, b) = (chain[a].0 as int, feds[a].reads, p[vars[a]]);
    let u = rows[a];
    let (low, under) = choose|low: Tuple, under: Record|
        #![trigger row_is(r, low, b), carried_row(r.input, feds[a].names, under, u.row)]
        row_is(r, low, b) && carried_row(r.input, feds[a].names, under, u.row) && forall|name: Text|

            !of_placeholder(name) && !of_window(name) ==> #[trigger] column(Value::Map(under), name)
                == column(Value::Map(low.row), name);
    let bare = choose|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && low == (Tuple {
            row: opentide_semantics::value::over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        });
    let n = r.bound.len() as int;
    let at = row_at(r, bare, b, n);
    assert(pairs_with(r.bound, (r.values)(b)).take(n) =~= pairs_with(r.bound, (r.values)(b)));
    assert(at.row == low.row);
    assert(fits(
        m.l,
        Ctx::Below(i as usize),
        own_ask(ctx, vars[a], b, cols_of(m, i), n),
        r.world,
        at,
    ));
    let input = m.l.inputs@[i];
    assert forall|name: Text|
        #![trigger is_carried(input, name)]
        is_carried(input, name) && !of_placeholder(name) && !of_window(name) implies one(
        column(Value::Map(t.row), above(input, name)),
    ) == one(column(Value::Map(at.row), name)) by {
        let full = above(input, name);
        assert(inputs_at(m.l, chain)[a] == input);
        assert(holds(u.row, full) && value_at(u.row, full) == one(column(Value::Map(under), name)));
        assert(holds(t.row, full) == holds(u.row, full) && value_at(t.row, full) == value_at(
            u.row,
            full,
        )) by {
            assert(above(inputs_at(m.l, chain)[a], name) == full);
        }
        reveal(column);
        assert(column(Value::Map(t.row), full) == value_at(t.row, full));
        lemma_one_once(column(Value::Map(under), name));
    }
    assert(fitted(m, ctx, vars, feds, w, t, p, chain, a, at));
}

/// Each input has a place among the joins.
proof fn lemma_placed(chain: Chained, len: int, i: int)
    requires
        chain.len() == len,
        0 <= i < len,
        forall|a: int| 0 <= a < len ==> (#[trigger] chain[a]).0 < len,
        forall|a: int, b: int|
            0 <= a < len && 0 <= b < len && a != b ==> (#[trigger] chain[a]).0 != (
            #[trigger] chain[b]).0,
    ensures
        exists|a: int| 0 <= a < len && (#[trigger] chain[a]).0 == i,
{
    let of = Seq::new(len as nat, |a: int| chain[a].0 as int);
    let all = vstd::set_lib::set_int_range(0, len);
    assert(of.no_duplicates());
    of.unique_seq_to_set();
    vstd::set_lib::lemma_int_range(0, len);
    assert(of.to_set().subset_of(all));
    vstd::set_lib::lemma_subset_equality(of.to_set(), all);
    assert(of.to_set().contains(i));
    let a = choose|a: int| 0 <= a < of.len() && of[a] == i;
    assert(chain[a].0 == i);
}

/// Each row of the joins, that of a member, fits what is asked of it.
pub(super) proof fn lemma_members_above(
    m: Made,
    ctx: Pages,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    w: World,
    here: Scope,
    t: Tuple,
    p: Picks,
)
    requires
        inputs_given(m, ctx, chain, vars, feds, w),
        named_apart(inputs_at(m.l, chain)),
        rows_apart(inputs_at(m.l, chain), own),
        taken(feds, own),
        joint(vars, own, vars.len() as int)(t, p),
        t.row == here.row,
        placeholders_there(m.l, asked_of(ctx, member_of(ctx, p)), w, here),
    ensures
        fits(m.l, Ctx::Above, asked_of(ctx, member_of(ctx, p)), w, here),
{
    let l = m.l;
    let len = l.inputs@.len() as int;
    let q = asked_of(ctx, member_of(ctx, p));
    let rows = lemma_joint_rows(inputs_at(l, chain), vars, own, len, t, p);
    let place = |i: int| choose|a: int| 0 <= a < len && (#[trigger] chain[a]).0 == i;
    let owns = |i: int|
        own_ask(
            ctx,
            vars[place(i)],
            p[vars[place(i)]],
            cols_of(m, i),
            feds[place(i)].reads.bound.len() as int,
        );
    let ats = |i: int|
        choose|at: Scope| #[trigger] fitted(m, ctx, vars, feds, w, t, p, chain, place(i), at);
    assert(l.inputs.len() == l.inputs@.len());
    assert forall|i: int| 0 <= i < len implies #[trigger] input_fits(
        l,
        q,
        owns(i),
        w,
        here,
        ats(i),
        i,
    ) && forall|name: Text|
        #![trigger is_carried(l.inputs@[i], name)]
        is_carried(l.inputs@[i], name) && !of_placeholder(name) && !of_window(name) ==> one(
            column(Value::Map(here.row), above(l.inputs@[i], name)),
        ) == one(column(Value::Map(ats(i).row), name)) by {
        lemma_placed(chain, len, i);
        let a = place(i);
        assert(0 <= a < len && chain[a].0 == i);
        assert(place_given(m, ctx, chain, vars, feds, w, a));
        assert(row_of_pick(vars, own, rows, p, a));
        lemma_fitted(m, ctx, chain, vars, feds, w, own, t, p, rows, a);
        assert(fitted(m, ctx, vars, feds, w, t, p, chain, a, ats(i)));
        let v = vars[a];
        let one_pick = only(v, p[v]);
        lemma_seen_own(ctx, variables(ctx.query), one_pick, p, v);
        assert(seen(owns(i), v) == seen(q, v));
    }
    assert forall|i: int, name: Text|
        #![trigger carried_name(l, i, name), is_carried(l.inputs@[i], name)]
        0 <= i < l.inputs@.len() && is_carried(l.inputs@[i], name) && !of_placeholder(name)
            && !of_window(name) implies one(column(Value::Map(here.row), carried_name(l, i, name)))
        == one(column(Value::Map(ats(i).row), name)) by {
        assert(input_fits(l, q, owns(i), w, here, ats(i), i));
        assert(carried_name(l, i, name) == above(l.inputs@[i], name));
    }
    assert(carries_inputs(l, here, ats));
    assert(inputs_fit(l, q, owns, w, here, ats));
    lemma_above_fits(l, q, owns, w, here, ats);
}

/// Setting the columns of a window changes no column that is read of an input.
proof fn lemma_window_reads(a: Record, b: Record, name: Text, most: nat)
    requires
        forall|n: Text| #[trigger]
            of_window(n) || holds(a, n) == holds(b, n) && value_at(a, n) == value_at(b, n),
        !of_window(name),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = most - 1;
        let stem = name.take(at);
        assert(!of_window(stem)) by {
            reveal_strlit("$w");
            if of_window(stem) {
                assert(name.subrange(0, 2) =~= "$w"@);
            }
        }
        lemma_found(a, stem);
        lemma_found(b, stem);
        assert(holds(a, stem) == holds(b, stem) && value_at(a, stem) == value_at(b, stem));
        lemma_window_reads(a, b, name, at as nat);
    }
}

/// So a row under a window reads as it did.
pub(super) proof fn lemma_under_window(lie: Option<Lie>, start: int, low: Tuple, name: Text)
    requires
        !of_window(name),
    ensures
        column(Value::Map(under_window(lie, start, low).row), name) == column(
            Value::Map(low.row),
            name,
        ),
{
    let is = under_window(lie, start, low).row;
    assert forall|n: Text| #[trigger]
        of_window(n) || holds(is, n) == holds(low.row, n) && value_at(is, n) == value_at(
            low.row,
            n,
        ) by {
        reveal_strlit("$w");
        reveal_strlit("$ws");
        reveal_strlit("$we");
        if !of_window(n) {
            assert("$ws"@.subrange(0, 2) =~= "$w"@);
            assert("$we"@.subrange(0, 2) =~= "$w"@);
            assert(n != "$ws"@ && n != "$we"@);
            if let Some(l) = lie {
                let first = opentide_semantics::value::with(low.row, "$ws"@, Value::Time(start));
                lemma_with(low.row, "$ws"@, Value::Time(start), n);
                lemma_with(first, "$we"@, Value::Time(start + l.size), n);
            }
        }
    }
    reveal(column);
    assert(of_window(name) || holds(is, name) == holds(low.row, name));
    lemma_window_reads(is, low.row, name, name.len());
}

/// The rows of a window that the joins take are rows of their inputs.
proof fn lemma_paned_taken(feds: Seq<Fed>, panes: Seq<Option<Lie>>, start: int)
    ensures
        taken(feds, one_pane(feds, panes, start)),
{
    let own = one_pane(feds, panes, start);
    assert forall|a: int, u: Tuple, b: Bound| #[trigger] own(a, u, b) implies exists|
        low: Tuple,
        under: Record,
    |
        #![trigger row_is(feds[a].reads, low, b), carried_row(feds[a].reads.input, feds[a].names, under, u.row)]
        row_is(feds[a].reads, low, b) && carried_row(
            feds[a].reads.input,
            feds[a].names,
            under,
            u.row,
        ) && forall|name: Text|
            !of_placeholder(name) && !of_window(name) ==> #[trigger] column(Value::Map(under), name)
                == column(Value::Map(low.row), name) by {
        assert(paned_row(feds[a], panes[a], start, u, b));
        let f = feds[a];
        let low = choose|low: Tuple| #[trigger]
            row_is(f.reads, low, b) && super::windowed::of_its_time(panes[a], start, low)
                && u.behind == low.behind && carried_row(
                f.reads.input,
                f.names,
                under_window(panes[a], start, low).row,
                u.row,
            ) && super::carried::only_carried(f.reads.input, f.names, u.row);
        let under = under_window(panes[a], start, low).row;
        assert forall|name: Text|
            !of_placeholder(name) && !of_window(name) implies #[trigger] column(
            Value::Map(under),
            name,
        ) == column(Value::Map(low.row), name) by {
            lemma_under_window(panes[a], start, low, name);
        }
    }
}

/// So each joined row of several inputs, that of a member in a window (`ruled::own_of`), fits
/// what is asked of it: what `row_keys::reads_match` asks of it first.
pub(super) proof fn lemma_matched_fit(
    m: Made,
    ctx: Pages,
    chain: Chained,
    vars: Seq<Text>,
    feds: Seq<Fed>,
    panes: Seq<Option<Lie>>,
    w: World,
    here: Scope,
    span: Option<Span>,
    mem: Member,
)
    requires
        inputs_given(m, ctx, chain, vars, feds, w),
        named_apart(inputs_at(m.l, chain)),
        rows_apart(inputs_at(m.l, chain), all_panes(feds, panes)),
        is_of(ctx, own_in(ctx, vars, feds, panes), here.row, span, mem),
        placeholders_there(m.l, asked_of(ctx, mem), w, here),
    ensures
        fits(m.l, Ctx::Above, asked_of(ctx, mem), w, here),
{
    let start = match span {
        Some(sp) => sp.start,
        None => 0,
    };
    let own = one_pane(feds, panes, start);
    let all = all_panes(feds, panes);
    let t = choose|t: Tuple|
        t.row == here.row && #[trigger] own_in(ctx, vars, feds, panes)(span)(t, mem);
    assert(joint(vars, own, vars.len() as int)(t, mem.picks) && mem == member_of(ctx, mem.picks));
    let inputs = inputs_at(m.l, chain);
    assert forall|i: int, u: Tuple, b: Bound, name: Text|
        #![trigger own(i, u, b), holds(u.row, name)]
        0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) implies of_placeholder(name)
        || exists|of: Text| name == #[trigger] above(inputs[i], of) by {
        assert(paned_row(feds[i], panes[i], start, u, b));
        assert(paned_in_some(feds[i], panes[i], u, b));
        assert(all(i, u, b));
    }
    lemma_paned_taken(feds, panes, start);
    lemma_members_above(m, ctx, chain, vars, feds, own, w, here, t, mem.picks);
}

} // verus!
