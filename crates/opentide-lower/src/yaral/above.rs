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
use super::fits::{
    carried_name, fits, fits_groups, fits_own, fits_paths, fits_stages, fits_tables,
    fits_variables, has, has_own, input_of, lemma_input_named, path_fits, path_value,
    placeholder_column, placeholder_input, read_term, result_column, stage_fits,
};
#[cfg(verus_keep_ghost)]
use super::carried::is_carried;
#[cfg(verus_keep_ghost)]
use super::gathering::{
    all_of, gathers_fields, group_column, group_fits, group_ready, path_at, path_ready,
};
#[cfg(verus_keep_ghost)]
use super::joint::of_placeholder;
#[cfg(verus_keep_ghost)]
use super::meaning::asked::Asked;
#[cfg(verus_keep_ghost)]
use super::meaning::fields::{
    reached,
    column_value, field_value, looked, or_zero, record, repeats, root_of, rootless, seen, start,
    steps_of, typed_after, whole,
};
#[cfg(verus_keep_ghost)]
use super::meaning::functions::{group, group_values};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::listed;
#[cfg(verus_keep_ghost)]
use super::meaning::held;
#[cfg(verus_keep_ghost)]
use super::{Ctx, Lowering};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::lemma_field;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_yaral::reading::{Call, Path as WrittenPath};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, lemma_plain_gives};

verus! {

/// What is asked of one input's event is what is asked of the joined events, of that input's
/// variable `v`: they differ only in what the other variables are, and in the placeholders.
pub(super) open spec fn asks_own(own: Asked, q: Asked, v: Text) -> bool {
    &&& own == (Asked { of: own.of, held: own.held, typed: own.typed, ..q })
    &&& seen(own, v) == seen(q, v)
}

/// The row of input `i` fits what is asked of its event.
pub(super) open spec fn input_fits(
    l: Lowering,
    q: Asked,
    own: Asked,
    w: World,
    here: Scope,
    row: Record,
    i: int,
) -> bool {
    &&& asks_own(own, q, l.inputs@[i].var@)
    &&& fits(l, Ctx::Below(i as usize), own, w, Scope { row, ..here })
    &&& !(l.inputs@[i].source is Stage)
    &&& forall|name: Text| #[trigger] has(l.inputs@[i], name) ==> !of_placeholder(name)
}

/// The joined row has under each input's names what the input's row has.
pub(super) open spec fn carries_inputs(l: Lowering, here: Scope, rows: spec_fn(int) -> Record) -> bool {
    forall|i: int, name: Text|
        #![trigger carried_name(l, i, name), is_carried(l.inputs@[i], name)]
        0 <= i < l.inputs@.len() && is_carried(l.inputs@[i], name) && !of_placeholder(name) ==> one(
            column(Value::Map(here.row), carried_name(l, i, name)),
        ) == one(column(Value::Map(rows(i)), name))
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
    rows: spec_fn(int) -> Record,
    i: int,
    name: Text,
    v: Value,
)
    requires
        0 <= i < l.inputs@.len(),
        carries_inputs(l, here, rows),
        is_carried(l.inputs@[i], name),
        !of_placeholder(name),
        gives(
            w,
            read_term(l, i, name, Ctx::Below(i as usize)),
            Scope { row: rows(i), ..here },
            v,
        ),
    ensures
        gives(w, read_term(l, i, name, Ctx::Above), here, v),
{
    assert(one(column(Value::Map(here.row), carried_name(l, i, name))) == one(
        column(Value::Map(rows(i)), name),
    ));
    lemma_gives_above(
        w,
        name,
        carried_name(l, i, name),
        Scope { row: rows(i), ..here },
        here,
        v,
    );
}

/// Each input fits.
pub(super) open spec fn inputs_fit(
    l: Lowering,
    q: Asked,
    owns: spec_fn(int) -> Asked,
    w: World,
    here: Scope,
    rows: spec_fn(int) -> Record,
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
    rows: spec_fn(int) -> Record,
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
            let (own, at) = (owns(i), Scope { row: rows(i), ..here });
            assert(input_fits(l, q, own, w, here, rows(i), i));
            assert(l.inputs.len() == l.inputs@.len());
            assert(path_fits(l, Ctx::Below(i as usize), own, w, at, path, all));
            assert(field_value(own, path) == field_value(q, path));
            lemma_same_whole(own, q, path);
            assert(path_value(own, path, all, steps) == path_value(q, path, all, steps));
            let name = super::spelled::read_name(steps, all);
            if super::fits::plain(l, path) && has(l.inputs@[i], name) && !(super::fits::names_itself(
                l.inputs@[i].source,
            ) && super::spelled::own_name(super::spelled::written_as(steps)) is Some) {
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
    rows: spec_fn(int) -> Record,
)
    requires
        inputs_fit(l, q, owns, w, here, rows),
    ensures
        fits_stages(l, Ctx::Above, q, w, here),
{
    assert forall|path: WrittenPath| #[trigger]
        stage_fits(l, Ctx::Above, q, w, here, path) by {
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
    rows: spec_fn(int) -> Record,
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
                let (own, at) = (owns(i), Scope { row: rows(i), ..here });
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
    rows: spec_fn(int) -> Record,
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
        let (own, at) = (owns(i), Scope { row: rows(i), ..here });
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
        assert forall|k: int| 0 <= k < call.args@.len() implies #[trigger] lists(own)[k] == lists(q)[k] by {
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
    rows: spec_fn(int) -> Record,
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
            let (own, at) = (owns(i), Scope { row: rows(i), ..here });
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
    rows: spec_fn(int) -> Record,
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

} // verus!
