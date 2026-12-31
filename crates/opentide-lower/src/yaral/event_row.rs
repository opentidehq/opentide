//! The columns of `outcome` in a query that does not group, over a row for each event: each is
//! set beside the columns that the lowering reads of the row, and changes none of them.
//!
//! What is proved: a column of a new name changes no other, nor what is looked up inside one
//! ([`lemma_column_beside`]); so a row that fits an event of the pages (`fits` at `Ctx::Above`)
//! fits it with the variable of each line, once its column is there ([`lemma_line_beside`]);
//! and each column has the value of its line ([`lemma_event_lines`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_core::ByteSpan;
use opentide_semantics::env::Scope;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::spelled::lemma_field;
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, over, place, value_at, with,
};
use opentide_yaral::reading::{Call, Kind, Line, Path};
use vstd::prelude::*;

use super::expr::ready;
use super::fits::{
    carried_name, fits, has, input_of, path_fits, path_value, placeholder_column,
    placeholder_input, proved_in, read_term, result_column, stage_fits,
};
use super::found::{ask_by, sets_of, values_by};
use super::gathering::{all_of, group_fits, group_ready, path_at, path_ready};
use super::group_row::{
    are_told_by, comes_before, in_turn, is_flat, lemma_asked_by, lemma_columns_told,
    lemma_steps_before, lines_asked, told_apart, told_from,
};
use super::lines::{Steps, asked_at, assigned, line_makes, steps_through};
use super::meaning::asked::Asked;
use super::meaning::fields::{column_value, field_value, list_at, seen, whole};
use super::meaning::functions::{group, group_values};
use super::meaning::{held, value};
use super::sifted::{pairs_with, reads_name, turned_told};
use super::{Ctx, Lowering};
use crate::form::{Term, Value as _};
use crate::told::rows::within;
use crate::told::{alike, gives, lemma_plain_gives, worth};

verus! {

// ---- A column beside others
/// Whether a column is neither another nor holds it: `a.b` is in `a` where a row has no `a.b`.
pub(super) open spec fn is_beside(x: Text, other: Text) -> bool {
    x != other && !(x + seq!['.']).is_prefix_of(other)
}

proof fn lemma_below_beside(row: Record, x: Text, v: Value, name: Text, most: nat)
    requires
        is_beside(x, name),
        most <= name.len(),
    ensures
        below(Value::Map(with(row, x, v)), name, most) == below(Value::Map(row), name, most),
    decreases most,
{
    if most > 1 {
        let at = most - 1;
        let first = name.take(at);
        lemma_below_beside(row, x, v, name, at as nat);
        lemma_with(row, x, v, first);
        opentide_semantics::demand::lemma_place(row, first);
        opentide_semantics::demand::lemma_place(with(row, x, v), first);
        if name[at] == '.' && x == first {
            assert((x + seq!['.']) =~= name.take(most as int));
            assert((x + seq!['.']).is_prefix_of(name));
        }
    }
}

/// A column that is set changes no other that it is beside.
pub(super) proof fn lemma_column_beside(row: Record, x: Text, v: Value, name: Text)
    requires
        is_beside(x, name),
    ensures
        column(Value::Map(with(row, x, v)), name) == column(Value::Map(row), name),
{
    reveal(column);
    lemma_with(row, x, v, name);
    lemma_below_beside(row, x, v, name, name.len());
}

/// So a column that is read has the value it had.
proof fn lemma_reads_beside(w: World, x: Text, v: Value, name: Text, s: Scope, was: Value)
    requires
        is_beside(x, name),
        gives(w, means::Term::Field(name, None), s, was),
    ensures
        gives(w, means::Term::Field(name, None), Scope { row: with(s.row, x, v), ..s }, was),
{
    let of = means::Term::Field(name, None);
    assert(one(column(Value::Map(s.row), name)) == was) by {
        reveal(gives);
        broadcast use lemma_field;

        assert(alike(s, s));
    }
    lemma_column_beside(s.row, x, v, name);
    lemma_plain_gives(w, of, Scope { row: with(s.row, x, v), ..s }, was);
}

// ---- What the lowering reads of a row
/// Whether the column of an outcome is beside each that the lowering reads of a row: those of
/// its inputs, their ids and times, the placeholders and the other outcomes.
pub(super) open spec fn leaves_room(l: Lowering, x: Text) -> bool {
    &&& is_flat(x)
    &&& forall|i: int, name: Text|
        0 <= i < l.inputs@.len() && (has(l.inputs@[i], name) || name == "$id"@ || name == "$time"@)
            ==> is_beside(x, #[trigger] carried_name(l, i, name))
    &&& forall|i: int, name: Text|
        l.placeholders.at(name) is Some ==> is_beside(
            x,
            #[trigger] carried_name(l, i, "$ph."@ + name),
        )
    &&& forall|name: Text| #[trigger] result_column(l, name, Ctx::Above) ==> is_beside(x, name)
}

/// What the pages read of events does not depend on what the variables hold.
proof fn lemma_held_aside(l: Lowering, q: Asked, r: Asked)
    requires
        r == (Asked { held: r.held, ..q }),
    ensures
        forall|name: Text| #[trigger] seen(r, name) == seen(q, name),
        forall|path: Path| #[trigger] field_value(r, path) == field_value(q, path),
        forall|path: Path| #[trigger] whole(r, path) == whole(q, path),
        forall|table: Text, name: Text| #[trigger]
            column_value(r, table, name) == column_value(q, table, name),
        forall|call: Call| #[trigger] group(r, call) == group(q, call),
        forall|call: Call| #[trigger]
            group_ready(l, Ctx::Above, r, call) == group_ready(l, Ctx::Above, q, call),
{
    assert forall|name: Text| #[trigger] seen(r, name) == seen(q, name) by {}
    assert forall|path: Path| #[trigger] whole(r, path) == whole(q, path) by {
        assert(seen(r, path.of@) == seen(q, path.of@));
        lemma_whole_aside(q, r, path);
    }
    assert forall|call: Call| #[trigger] group_values(r, call) == group_values(q, call) by {
        lemma_values_aside(q, r, call);
    }
    assert forall|call: Call| #[trigger]
        group_ready(l, Ctx::Above, r, call) == group_ready(l, Ctx::Above, q, call) by {
        assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] path_ready(
            l,
            r,
            path_at(call, i),
        ) == path_ready(l, q, path_at(call, i)) by {
            assert(seen(r, path_at(call, i).of@) == seen(q, path_at(call, i).of@));
        }
        assert(all_of(r, call) == all_of(q, call)) by {
            assert(Seq::new(call.args@.len(), |i: int| whole(r, path_at(call, i))) =~= Seq::new(
                call.args@.len(),
                |i: int| whole(q, path_at(call, i)),
            ));
        }
    }
}

proof fn lemma_whole_aside(q: Asked, r: Asked, path: Path)
    requires
        r == (Asked { held: r.held, ..q }),
    ensures
        whole(r, path) == whole(q, path),
{
    use super::meaning::asked::Root;
    use super::meaning::fields::{
        or_zero,
        reached,
        record,
        root_of,
        rootless,
        start,
        steps_of,
        typed_after,
    };
    use opentide_semantics::value::listed;

    let of = seen(q, path.of@);
    let steps = steps_of(path);
    let (root, under) = (root_of(of.from, steps), rootless(steps));
    let typed = typed_after(start(root), under);
    let found = reached(start(root), record(of), Seq::empty(), under);
    assert(Seq::new(found.len(), |i: int| listed(or_zero(r, typed, found[i]))) =~= Seq::new(
        found.len(),
        |i: int| listed(or_zero(q, typed, found[i])),
    ));
    assert(list_at(r, of, root, under) == list_at(q, of, root, under));
}

proof fn lemma_values_aside(q: Asked, r: Asked, call: Call)
    requires
        r == (Asked { held: r.held, ..q }),
        forall|path: Path| #[trigger] whole(r, path) == whole(q, path),
    ensures
        group_values(r, call) == group_values(q, call),
{
    let of = |q: Asked|
        Seq::new(
            call.args@.len(),
            |i: int|
                match call.args@[i].value {
                    Some(part) => match part.is {
                        Kind::Field(path) => whole(q, path),
                        _ => Seq::empty(),
                    },
                    None => Seq::empty(),
                },
        );
    assert(of(r) =~= of(q));
}

/// Whether a number, where there is one, is that of an input.
pub(super) open spec fn is_input(l: Lowering, of: Option<int>) -> bool {
    of matches Some(i) ==> 0 <= i < l.inputs@.len()
}

/// A lowering in which these names are defined.
pub(super) open spec fn defining<'a, 's>(l: Lowering<'a, 's>, of: Lowering<'a, 's>) -> Lowering<
    'a,
    's,
> {
    Lowering { defined: of.defined, ..l }
}

/// Whether a lowering is another in which one more variable has its value.
pub(super) open spec fn defines_one(l: Lowering, next: Lowering, x: Text) -> bool {
    &&& next == defining(l, next)
    &&& next.defined.at(x) is Some
    &&& forall|other: Text| other != x ==> #[trigger] next.defined.at(other) == l.defined.at(other)
}

/// A row with the column of an outcome fits what is asked after its line.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_line_beside(
    l: Lowering,
    next: Lowering,
    q: Asked,
    w: World,
    s: Scope,
    x: Text,
    v: Value,
)
    requires
        fits(l, Ctx::Above, q, w, s),
        leaves_room(l, x),
        defines_one(l, next, x),
        l.outcomes.has(x) && l.rows,
        one(v) == v,
    ensures
        fits(
            next,
            Ctx::Above,
            Asked { held: q.held.insert(x, v), ..q },
            w,
            Scope { row: with(s.row, x, v), ..s },
        ),
{
    let r = Asked { held: q.held.insert(x, v), ..q };
    let now = Scope { row: with(s.row, x, v), ..s };
    lemma_held_aside(l, q, r);
    assert forall|name: Text, was: Value|
        is_beside(x, name) && #[trigger] gives(
            w,
            means::Term::Field(name, None),
            s,
            was,
        ) implies gives(w, means::Term::Field(name, None), now, was) by {
        lemma_reads_beside(w, x, v, name, s, was);
    }
    assert forall|variable: Text| #[trigger] is_input(l, input_of(l, variable)) by {
        super::fits::lemma_same_input(l.inputs@, l.inputs@, variable, 0);
    }
    assert forall|variable: Text| #[trigger] input_of(next, variable) == input_of(l, variable) by {}
    assert forall|i: int, name: Text| #[trigger]
        read_term(next, i, name, Ctx::Above) == read_term(l, i, name, Ctx::Above) && read_term(
            l,
            i,
            name,
            Ctx::Above,
        ) == means::Term::Field(carried_name(l, i, name), None) by {
        assert(carried_name(next, i, name) == carried_name(l, i, name));
    }
    assert forall|path: Path, all: bool| #[trigger]
        path_fits(next, Ctx::Above, r, w, now, path, all) by {
        assert(path_fits(l, Ctx::Above, q, w, s, path, all));
        assert(is_input(l, input_of(l, path.of@)));
        lemma_path_beside(l, next, q, r, w, s, now, x, path, all);
    }
    assert forall|path: Path| #[trigger] stage_fits(next, Ctx::Above, r, w, now, path) by {
        assert(stage_fits(l, Ctx::Above, q, w, s, path));
        assert(is_input(l, input_of(l, path.of@)));
        lemma_stage_beside(l, next, q, r, w, s, now, x, path);
    }
    assert(is_input(l, input_of(l, Seq::empty())));
    assert forall|call: Call| #[trigger] group_fits(next, Ctx::Above, r, w, now, call) by {
        assert(group_fits(l, Ctx::Above, q, w, s, call));
        lemma_group_beside(l, next, q, r, w, s, now, x, call);
    }
    assert forall|name: Text| #[trigger] result_column(next, name, Ctx::Above) implies gives(
        w,
        means::Term::Field(name, None),
        now,
        held(r, name),
    ) by {
        if name == x {
            lemma_with(s.row, x, v, x);
            super::group_row::lemma_column(now.row, x);
            lemma_plain_gives(w, means::Term::Field(x, None), now, v);
        } else {
            assert(next.defined.at(name) == l.defined.at(name));
            assert(result_column(l, name, Ctx::Above));
            assert(held(r, name) == held(q, name));
        }
    }
    assert forall|name: Text| #[trigger] placeholder_column(next, name, Ctx::Above) implies gives(
        w,
        read_term(
            next,
            placeholder_input(next.placeholders.at(name)->0, Ctx::Above),
            "$ph."@ + name,
            Ctx::Above,
        ),
        now,
        held(r, name),
    ) by {
        assert(name != x);
        assert(next.defined.at(name) == l.defined.at(name));
        assert(placeholder_column(l, name, Ctx::Above));
        let i = placeholder_input(l.placeholders.at(name)->0, Ctx::Above);
        assert(is_beside(x, carried_name(l, i, "$ph."@ + name)));
        assert(held(r, name) == held(q, name));
    }
    assert(super::fits::fits_tables(next, Ctx::Above, r, w, now)) by {
        assert forall|table: Text, name: Text|
            #![trigger column_value(r, table, name)]
            input_of(next, "%"@ + table) matches Some(i) ==> super::fits::stands_here(
                next,
                Ctx::Above,
                r,
                i,
            ) ==> has(next.inputs@[i], name) ==> gives(
                w,
                read_term(next, i, name, Ctx::Above),
                now,
                column_value(r, table, name),
            ) by {
            assert(is_input(l, input_of(l, "%"@ + table)));
            assert(column_value(r, table, name) == column_value(q, table, name));
            if let Some(i) = input_of(l, "%"@ + table) {
                assert(input_of(next, "%"@ + table) == Some(i));
                assert(seen(r, l.inputs@[i].var@) == seen(q, l.inputs@[i].var@));
                if super::fits::stands_here(next, Ctx::Above, r, i) && has(l.inputs@[i], name) {
                    assert(gives(
                        w,
                        read_term(l, i, name, Ctx::Above),
                        s,
                        column_value(q, table, name),
                    ));
                    assert(is_beside(x, carried_name(l, i, name)));
                }
            }
        }
    }
    assert(super::fits::fits_own(next, Ctx::Above, r, w, now)) by {
        assert forall|i: int, name: Text|
            #![trigger read_term(next, i, name, Ctx::Above)]
            0 <= i < next.inputs@.len() && super::fits::stands_here(next, Ctx::Above, r, i)
                && super::fits::has_own(next.inputs@[i].source) && (name == "$id"@ || name
                == "$time"@) implies gives(
            w,
            read_term(next, i, name, Ctx::Above),
            now,
            super::meaning::fields::looked(
                super::meaning::fields::record(seen(r, next.inputs@[i].var@)),
                name,
            ),
        ) by {
            assert(read_term(next, i, name, Ctx::Above) == read_term(l, i, name, Ctx::Above));
            assert(is_beside(x, carried_name(l, i, name)));
            assert(seen(r, l.inputs@[i].var@) == seen(q, l.inputs@[i].var@));
        }
    }
    assert(super::fits::fits_groups(next, Ctx::Above, r, w, now));
    assert(super::fits::fits_paths(next, Ctx::Above, r, w, now));
    assert(super::fits::fits_stages(next, Ctx::Above, r, w, now));
    assert(super::fits::fits_variables(next, Ctx::Above, r, w, now));
    assert forall|i: int| 0 <= i < next.inputs@.len() implies super::fits::comes_from(
        (#[trigger] next.inputs@[i]).source,
        seen(r, next.inputs@[i].var@).from,
    ) by {
        assert(seen(r, l.inputs@[i].var@) == seen(q, l.inputs@[i].var@));
    }
}

/// The column of a `group` stays.
proof fn lemma_group_beside(
    l: Lowering,
    next: Lowering,
    q: Asked,
    r: Asked,
    w: World,
    s: Scope,
    now: Scope,
    x: Text,
    call: Call,
)
    requires
        group_fits(l, Ctx::Above, q, w, s, call),
        next == defining(l, next),
        leaves_room(l, x),
        group(r, call) == group(q, call),
        group_ready(l, Ctx::Above, r, call) == group_ready(l, Ctx::Above, q, call),
        is_input(l, input_of(l, Seq::empty())),
        forall|name: Text, was: Value|
            is_beside(x, name) && #[trigger] gives(w, means::Term::Field(name, None), s, was)
                ==> gives(w, means::Term::Field(name, None), now, was),
    ensures
        group_fits(next, Ctx::Above, r, w, now, call),
{
    use super::fits::steps_at;
    use super::gathering::{gathers_fields, group_column};
    use super::spelled::written_as;

    if gathers_fields(call) {
        let i = input_of(l, Seq::empty());
        assert(input_of(next, Seq::empty()) == i);
        assert forall|i: int| 0 <= i < call.args@.len() implies #[trigger] path_ready(
            next,
            r,
            path_at(call, i),
        ) == path_ready(l, r, path_at(call, i)) by {
            let path = path_at(call, i);
            assert(input_of(next, path.of@) == input_of(l, path.of@));
            assert(super::fits::plain(next, path) == super::fits::plain(l, path));
            assert(super::fits::steps_at(next, path) == super::fits::steps_at(l, path));
        }
        assert(group_ready(next, Ctx::Above, r, call) == group_ready(l, Ctx::Above, r, call));
        assert(Seq::new(call.args@.len(), |i: int| written_as(steps_at(next, path_at(call, i))))
            =~= Seq::new(call.args@.len(), |i: int| written_as(steps_at(l, path_at(call, i))))) by {
            assert forall|i: int| 0 <= i < call.args@.len() implies steps_at(
                next,
                #[trigger] path_at(call, i),
            ) == steps_at(l, path_at(call, i)) by {
                let path = path_at(call, i);
                assert(input_of(next, path.of@) == input_of(l, path.of@));
            }
        }
        assert(group_column(next, call) == group_column(l, call));
        if let Some(i) = i {
            let name = group_column(l, call);
            assert(carried_name(next, i, name) == carried_name(l, i, name));
        }
    }
}

/// A path's column stays.
proof fn lemma_path_beside(
    l: Lowering,
    next: Lowering,
    q: Asked,
    r: Asked,
    w: World,
    s: Scope,
    now: Scope,
    x: Text,
    path: Path,
    all: bool,
)
    requires
        path_fits(l, Ctx::Above, q, w, s, path, all),
        next == defining(l, next),
        leaves_room(l, x),
        forall|name: Text| #[trigger] seen(r, name) == seen(q, name),
        field_value(r, path) == field_value(q, path),
        whole(r, path) == whole(q, path),
        is_input(l, input_of(l, path.of@)),
        forall|name: Text, was: Value|
            is_beside(x, name) && #[trigger] gives(w, means::Term::Field(name, None), s, was)
                ==> gives(w, means::Term::Field(name, None), now, was),
    ensures
        path_fits(next, Ctx::Above, r, w, now, path, all),
{
    use super::fits::{located, plain};
    use super::spelled::read_name;

    assert(input_of(next, path.of@) == input_of(l, path.of@));
    assert(located(next, path) == located(l, path));
    assert(plain(next, path) == plain(l, path));
    if let Some((i, steps)) = located(l, path) {
        let name = read_name(steps, all);
        assert(seen(r, l.inputs@[i].var@) == seen(q, l.inputs@[i].var@));
        assert(carried_name(next, i, name) == carried_name(l, i, name));
        assert(path_value(r, path, all, steps) == path_value(q, path, all, steps));
    }
}

/// A stage's column stays.
proof fn lemma_stage_beside(
    l: Lowering,
    next: Lowering,
    q: Asked,
    r: Asked,
    w: World,
    s: Scope,
    now: Scope,
    x: Text,
    path: Path,
)
    requires
        stage_fits(l, Ctx::Above, q, w, s, path),
        next == defining(l, next),
        leaves_room(l, x),
        forall|name: Text| #[trigger] seen(r, name) == seen(q, name),
        field_value(r, path) == field_value(q, path),
        is_input(l, input_of(l, path.of@)),
        forall|name: Text, was: Value|
            is_beside(x, name) && #[trigger] gives(w, means::Term::Field(name, None), s, was)
                ==> gives(w, means::Term::Field(name, None), now, was),
    ensures
        stage_fits(next, Ctx::Above, r, w, now, path),
{
    use super::fits::{is_bound_of, located, plain};
    use super::spelled::written_as;

    assert(input_of(next, path.of@) == input_of(l, path.of@));
    assert(located(next, path) == located(l, path));
    assert(plain(next, path) == plain(l, path));
    if let Some((i, steps)) = located(l, path) {
        let name = written_as(steps);
        let source = l.inputs@[i].source;
        assert(seen(r, l.inputs@[i].var@) == seen(q, l.inputs@[i].var@));
        assert(carried_name(next, i, name) == carried_name(l, i, name));
        assert(is_bound_of(next, source, name) == is_bound_of(l, source, name));
    }
}

// ---- The lines
/// Whether the variables of the lines are read as columns, whose names leave room for each
/// other and for the columns that are read of the row.
pub(super) open spec fn lines_leave_room(steps: Steps, lines: Seq<Line>, l: Lowering) -> bool {
    &&& l.rows
    &&& forall|k: int|
        0 <= k < lines.len() ==> {
            let (x, _) = assigned(#[trigger] lines[k])->0;
            l.outcomes.has(x) && leaves_room(defining(l, steps.at[k]), x)
        }
}

/// Each line of a query that does not group defines its variable.
proof fn lemma_line_defines(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    aggregating: bool,
    l: Lowering,
    k: int,
)
    requires
        steps_through(steps, lines, grouped, aggregating),
        0 <= k < lines.len(),
        assigned(lines[k]) is Some,
    ensures
        defines_one(
            defining(l, steps.at[k]),
            defining(l, steps.at[k + 1]),
            ({
                let (x, _) = assigned(lines[k])->0;
                x
            }),
        ),
        steps.mid[k].defined == steps.at[k].defined,
{
    assert(line_makes(
        steps.at[k],
        steps.mid[k],
        steps.at[k + 1],
        steps.made[k],
        steps.made[k + 1],
        lines[k],
        grouped,
        aggregating,
    ));
}

/// After each line the row fits what is asked then.
#[verifier::spinoff_prover]
proof fn lemma_after_lines(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    columns: Seq<(String, Term, ByteSpan)>,
    l: Lowering,
    q: Asked,
    w: World,
    s: Scope,
    i: int,
)
    requires
        steps_through(steps, lines, grouped, false),
        in_turn(lines, 0),
        columns.len() == lines.len(),
        are_told_by(steps, lines, 0, false, columns),
        lines_asked(steps, lines, 0, Ctx::Above, q),
        lines_leave_room(steps, lines, l),
        fits(defining(l, steps.at[0]), Ctx::Above, q, w, s),
        0 <= i <= lines.len(),
    ensures
        fits(
            defining(l, steps.at[i]),
            Ctx::Above,
            asked_at(q, lines, i),
            w,
            Scope {
                row: over(
                    s.row,
                    pairs_with(
                        sets_of(columns),
                        values_by(asked_at(q, lines, 0), told_from(lines, 0)),
                    ).take(i),
                ),
                ..s
            },
        ),
    decreases i,
{
    hide(ready);
    hide(fits);
    hide(leaves_room);
    hide(steps_through);
    let told = told_from(lines, 0);
    let from = asked_at(q, lines, 0);
    let values = values_by(from, told);
    let pairs = pairs_with(sets_of(columns), values);
    assert(from == q) by {
        assert(lines.take(0).len() == 0);
    }
    if i == 0 {
        assert(pairs.take(0).len() == 0);
        assert(Scope { row: over(s.row, pairs.take(0)), ..s } == s);
    } else {
        let k = i - 1;
        lemma_after_lines(steps, lines, grouped, columns, l, q, w, s, k);
        lemma_asked_by(q, lines, 0, k);
        let (x, of) = assigned(lines[k])->0;
        let before = asked_at(q, lines, k);
        let v = values[k];
        assert(told[k] == (x, of));
        assert(v == value(before, of, 0));
        assert(columns[k].0@ == x);
        assert(pairs[k] == (x, v));
        assert(pairs.take(i).drop_last() =~= pairs.take(k));
        assert(pairs.take(i).last() == pairs[k]);
        let here = Scope { row: over(s.row, pairs.take(k)), ..s };
        lemma_line_defines(steps, lines, grouped, false, l, k);
        assert(one(v) == v);
        lemma_line_beside(
            defining(l, steps.at[k]),
            defining(l, steps.at[i]),
            before,
            w,
            here,
            x,
            v,
        );
        let next = lines.take(i);
        assert(next.drop_last() =~= lines.take(k));
        assert(next.last() == lines[k]);
        assert(asked_at(q, lines, i) == Asked { held: before.held.insert(x, v), ..before });
    }
}

/// The columns of `outcome` over the row of an event have the values that the pages give their
/// variables, and with them the row fits what is asked of the event after every line.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_event_lines(
    steps: Steps,
    lines: Seq<Line>,
    grouped: bool,
    l: Lowering,
    q: Asked,
    w: World,
    s: Scope,
)
    requires
        steps_through(steps, lines, grouped, false),
        proved_in(steps.at[0]),
        in_turn(lines, 0),
        lines_asked(steps, lines, 0, Ctx::Above, q),
        lines_leave_room(steps, lines, l),
        comes_before(steps.at[lines.len() as int], l),
        fits(defining(l, steps.at[0]), Ctx::Above, q, w, s),
        told_apart(
            w,
            sets_of(steps.made[lines.len() as int].rows),
            s,
            s.row,
            values_by(q, told_from(lines, 0)),
        ),
    ensures
        ({
            let set = sets_of(steps.made[lines.len() as int].rows);
            let told = told_from(lines, 0);
            let values = values_by(q, told);
            let end = asked_at(q, lines, lines.len() as int);
            &&& turned_told(w, set, s, s.row, values)
            &&& ask_by(q, told, told.len() as int) == end
            &&& fits(
                defining(l, steps.at[lines.len() as int]),
                Ctx::Above,
                end,
                w,
                Scope { row: over(s.row, pairs_with(set, values)), ..s },
            )
        }),
{
    hide(ready);
    hide(fits);
    hide(leaves_room);
    hide(comes_before);
    hide(steps_through);
    let n = lines.len() as int;
    let columns = steps.made[n].rows;
    let set = sets_of(columns);
    let told = told_from(lines, 0);
    let values = values_by(q, told);
    let pairs = pairs_with(set, values);
    assert(asked_at(q, lines, 0) == q) by {
        assert(lines.take(0).len() == 0);
    }
    lemma_columns_told(steps, lines, 0, grouped, false, n);
    assert forall|i: int| 0 <= i < columns.len() implies worth(
        w,
        #[trigger] set[i].1,
        Scope { row: over(s.row, pairs.take(i)), ..s },
        values[i],
    ) by {
        let here = Scope { row: over(s.row, pairs.take(i)), ..s };
        let before = asked_at(q, lines, i);
        lemma_after_lines(steps, lines, grouped, columns, l, q, w, s, i);
        lemma_asked_by(q, lines, 0, i);
        lemma_steps_before(steps, lines, grouped, false, 0, i);
        lemma_steps_before(steps, lines, grouped, false, i, n);
        super::group_row::lemma_before_on(steps.mid[i], steps.at[n], l);
        lemma_line_defines(steps, lines, grouped, false, l, i);
        assert(super::fits::widens(steps.mid[i], defining(l, steps.at[i]))) by {
            reveal(comes_before);
        }
        super::fits::lemma_fits_fewer(
            steps.mid[i],
            defining(l, steps.at[i]),
            Ctx::Above,
            before,
            w,
            here,
        );
        let (x, of) = assigned(lines[i])->0;
        assert(columns[i].0@ == x);
        assert(told[i] == (x, of));
        assert(ready(steps.at[i], Ctx::Above, before, of, 0));
        assert(values[i] == value(before, of, 0));
        assert(super::meaning::value_in(before, of, 0, None) == value(before, of, 0));
        assert(set[i].1 == columns[i].1);
    }
    assert(turned_told(w, set, s, s.row, values)) by {
        assert forall|i: int, b: int|
            #![trigger set[i], pairs.take(b)]
            0 <= b <= i < set.len() && (forall|c: int|
                b <= c < i ==> !#[trigger] reads_name(set[i].1.formal(), set[c].0@)) implies worth(
            w,
            set[i].1,
            Scope { row: over(s.row, pairs.take(b)), ..s },
            values[i],
        ) by {
            if b == i {
                assert(worth(
                    w,
                    set[i].1,
                    Scope { row: over(s.row, pairs.take(i)), ..s },
                    values[i],
                ));
            }
        }
    }
    lemma_asked_by(q, lines, 0, n);
    lemma_after_lines(steps, lines, grouped, columns, l, q, w, s, n);
    assert(pairs.take(n) =~= pairs);
}

} // verus!
