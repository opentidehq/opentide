//! Verus: proved in #5242
//!
//! What a union of parts gives that know their columns differently: each row of a part, with
//! each column where the union has it, and nothing in those that the part lacks or that two
//! parts give two types.
//!
//! [`unions`] says what the lowering writes: a `map` over the plan of each part that has to
//! move a column. [`lemma_unions_give`] ties it to
//! [`all_united`], which [`from_union`](super::stages::from_union) and
//! [`fork_union`](super::stages::fork_union) are made of.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple};
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, one, over, own, place, value_at,
};
use vstd::prelude::*;

use super::columns_proof::{
    apart, flat, flat_row, is_remade, known_to, lemma_doubled_one, lemma_flat_reads, lemma_mark_begins,
    lemma_one_flat, lemma_one_one, lemma_over_flat, lemma_place_named, lemma_same_remakes, lemma_stored_kinds,
    lemma_tidy_remade, marked, no_other, remade_tuple, remakes, same_row, tidy, tidy_row,
    unmarked,
};
use super::evaluated_proof::{lemma_map_names, lemma_stays};
use super::fits::{named_type, said_single, singles_hold};
use super::meaning::{Columns, stored};
use super::sorted_proof::{is_own, lemma_gives_weaker};
use super::staged::{How, gives, gives_so, is_read, singles};
use super::stages::{
    Flow, Told, all_rows, all_typed, all_united, asked, cell, is_named, may_have, nulled, part_single, part_type,
    row_united, table_united, two_types, type_unsaid, union_typed, unites,
};
use super::united::{
    all_home, all_set_home, cols_each, gives_home, half_said, home_value, is_nulled, is_set, is_undecided,
    joins_columns, moves_home, plans_each, rests, sets_homes, stored_by_all, unions,
};
use super::united_proof::{Part, alike, cols_in, lemma_gives_union, one_of_each, rows_of_each};
use super::value::{Ty, doubled};
use super::{expr, meaning};
use crate::form::{Plan, Term, Value as _};
use crate::made::nodes::is_node;
use crate::made::{each, each_pair, pair, says_plan, says_term};
use crate::told::worth;

verus! {

// The columns --------------------------------------------------------------------------
/// The columns that the lowering makes of some parts are those of their union.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_joined_unites(parts: Seq<Columns>, nulls: bool, of: Columns)
    requires
        joins_columns(parts, nulls, of),
        parts.len() > 0,
        forall|i: int| 0 <= i < parts.len() ==> apart(#[trigger] parts[i]),
    ensures
        unites(parts, nulls, of),
        apart(of),
{
    assert forall|name: Text| may_have(of, name) implies union_typed(
        parts,
        nulls,
        name,
        #[trigger] part_type(of, name),
    ) by {
        if !of.known.contains_key(name) {
            lemma_unnamed_typed(parts, nulls, of, name);
        }
    }
    assert forall|name: Text| of.known.contains_key(name) implies (
    #[trigger] of.known[name]).stored == doubled(name) || own(of.known[name].stored)
        && !is_own(of.known[name].stored) by {
        if of.known[name].stored != doubled(name) {
            assert(stored_by_all(parts, name, of.known[name].stored));
            assert(stored(parts[0], name) == of.known[name].stored);
            lemma_stored_kinds(parts[0], name);
        }
    }
    assert forall|a: Text, b: Text| #[trigger] stored(of, a) == #[trigger] stored(of, b) implies a
        == b by {
        lemma_place_of(parts, nulls, of, a);
        lemma_place_of(parts, nulls, of, b);
        lemma_stored_kinds(parts[0], a);
        lemma_stored_kinds(parts[0], b);
        lemma_doubled_one(a, b);
    }
}

/// Where the union has a column: under its own name, or where each part has it.
proof fn lemma_place_of(parts: Seq<Columns>, nulls: bool, of: Columns, name: Text)
    requires
        joins_columns(parts, nulls, of),
    ensures
        stored(of, name) == doubled(name) || of.known.contains_key(name) && stored_by_all(
            parts,
            name,
            stored(of, name),
        ),
{
}

/// The type of a column that no part names.
proof fn lemma_unnamed_typed(parts: Seq<Columns>, nulls: bool, of: Columns, name: Text)
    requires
        joins_columns(parts, nulls, of),
        !of.known.contains_key(name),
        may_have(of, name),
    ensures
        union_typed(parts, nulls, name, part_type(of, name)),
{
    let ty = part_type(of, name);
    assert forall|i: int| 0 <= i < parts.len() && may_have(#[trigger] parts[i], name) implies (
    parts[i]).open && part_type(parts[i], name) == if parts[i].ecs {
        meaning::ecs_type(name)
    } else {
        Ty::Unknown
    } by {
        assert(!is_named(parts[i], name));
    }
    assert(!two_types(parts, name));
    if of.ecs {
        assert(all_typed(parts, name, ty));
    } else {
        let j = choose|j: int| 0 <= j < parts.len() && (#[trigger] parts[j]).open && !parts[j].ecs;
        assert(may_have(parts[j], name));
        if exists|t: Ty| #[trigger] all_typed(parts, name, t) {
            let t = choose|t: Ty| #[trigger]
                all_typed(parts, name, t);
            assert(t is Unknown);
        }
    }
}

/// The columns of a union that are null, by what the engine answers.
pub(super) open spec fn nulled_names(parts: Seq<Columns>, nulls: bool, e: Env) -> Set<Text> {
    names_in(parts).filter(
        |name: Text|
            is_nulled(parts, nulls, e, name) && exists|i: int|
                0 <= i < parts.len() && is_named(#[trigger] parts[i], name),
    )
}

/// The names of the columns of some parts, and `@timestamp`.
pub(super) open spec fn names_in(parts: Seq<Columns>) -> Set<Text>
    decreases parts.len(),
{
    if parts.len() == 0 {
        Set::empty().insert("@timestamp"@)
    } else {
        names_in(parts.drop_last()).union(parts.last().known.dom())
    }
}

/// Each name of a part is one of them.
proof fn lemma_names_in(parts: Seq<Columns>)
    ensures
        names_in(parts).contains("@timestamp"@),
        forall|i: int, name: Text|
            0 <= i < parts.len() && #[trigger] is_named(parts[i], name) ==> names_in(
                parts,
            ).contains(name),
    decreases parts.len(),
{
    if parts.len() > 0 {
        let less = parts.drop_last();
        lemma_names_in(less);
        assert forall|i: int, name: Text|
            0 <= i < parts.len() && #[trigger] is_named(parts[i], name) implies names_in(
            parts,
        ).contains(name) by {
            if i < less.len() {
                assert(is_named(less[i], name));
            }
        }
    }
}

/// Which those are.
proof fn lemma_nulled_has(parts: Seq<Columns>, nulls: bool, e: Env, name: Text)
    ensures
        nulled_names(parts, nulls, e).contains(name) == (is_nulled(parts, nulls, e, name) && exists|
            i: int,
        |
            0 <= i < parts.len() && is_named(#[trigger] parts[i], name)),
{
    lemma_names_in(parts);
}

/// Whether these may be null in a union: in a `FORK` none is.
pub(super) open spec fn may_null(parts: Seq<Columns>, nulls: bool, names: Set<Text>) -> bool {
    if nulls {
        nulled(parts, names)
    } else {
        names == Set::<Text>::empty()
    }
}

/// Those are such.
proof fn lemma_nulled_names(parts: Seq<Columns>, nulls: bool, e: Env)
    ensures
        may_null(parts, nulls, nulled_names(parts, nulls, e)),
{
    let names = nulled_names(parts, nulls, e);
    if nulls {
        assert forall|name: Text| #[trigger] two_types(parts, name) implies names.contains(
            name,
        ) by {
            let (i, j) = choose|i: int, j: int|
                {
                    &&& 0 <= i < j < parts.len()
                    &&& may_have(#[trigger] parts[i], name)
                    &&& may_have(#[trigger] parts[j], name)
                    &&& !(part_type(parts[i], name) is Unknown)
                    &&& !(part_type(parts[j], name) is Unknown)
                    &&& part_type(parts[i], name) != part_type(parts[j], name)
                };
            assert(is_named(parts[i], name) || is_named(parts[j], name));
            lemma_nulled_has(parts, nulls, e, name);
        }
        assert forall|name: Text| #[trigger] names.contains(name) implies two_types(parts, name)
            || type_unsaid(parts, name) by {
            lemma_nulled_has(parts, nulls, e, name);
            if !two_types(parts, name) {
                assert(half_said(parts, name));
                let i = choose|i: int|
                    0 <= i < parts.len() && may_have(#[trigger] parts[i], name) && part_type(
                        parts[i],
                        name,
                    ) is Unknown;
                let j = choose|j: int|
                    0 <= j < parts.len() && may_have(#[trigger] parts[j], name) && !(part_type(
                        parts[j],
                        name,
                    ) is Unknown);
                assert(i != j);
                assert(may_have(parts[i], name) && may_have(parts[j], name));
            }
        }
    } else {
        assert(names =~= Set::empty());
    }
}

// One row ------------------------------------------------------------------------------
/// What the `map` over a part is made with.
pub(super) ghost struct Home {
    /// The columns it sets.
    pub set: Seq<(String, Term)>,
    /// The part's columns.
    pub of: Columns,
    /// The union's.
    pub all: Columns,
    /// Those of every part.
    pub parts: Seq<Columns>,
    /// Whether two types make a column null.
    pub nulls: bool,
}

/// The column that entry `k` sets.
spec fn name_at(m: Home, k: int) -> Text {
    choose|name: Text| #[trigger]
        m.all.known.contains_key(name) && m.set[k].0@ == stored(m.all, name) && gives_home(
            m.set[k].1,
            m.of,
            m.parts,
            m.nulls,
            name,
        )
}

/// What it sets it to.
spec fn value_to(m: Home, e: Env, row: Record, name: Text) -> Value {
    home_value(e, row, m.of, m.parts, m.nulls, name)
}

/// What the `map` sets of a row.
spec fn home_cells(m: Home, e: Env, row: Record) -> Record {
    Seq::new(m.set.len(), |k: int| (m.set[k].0@, value_to(m, e, row, name_at(m, k))))
}

/// The row that it makes.
spec fn home_row(m: Home, e: Env) -> spec_fn(Record) -> Record {
    |row: Record| over(row, home_cells(m, e, row))
}

/// Whether this is the `map` over one of the parts.
spec fn is_home(m: Home) -> bool {
    &&& joins_columns(m.parts, m.nulls, m.all)
    &&& sets_homes(m.set, m.of, m.all, m.parts, m.nulls)
    &&& exists|i: int| 0 <= i < m.parts.len() && #[trigger] m.parts[i] == m.of
    &&& forall|i: int| 0 <= i < m.parts.len() ==> apart(#[trigger] m.parts[i])
}

/// What the row has at a place that the union has for a column, or has no column at.
proof fn lemma_home_at(m: Home, e: Env, row: Record, at: Text)
    requires
        is_home(m),
        flat_row(row),
    ensures
        is_set(m.set, at) ==> exists|name: Text| #[trigger]
            m.all.known.contains_key(name) && stored(m.all, name) == at && (may_have(m.of, name)
                || m.nulls && two_types(m.parts, name)) && value_at(home_row(m, e)(row), at)
                == value_to(m, e, row, name),
        !is_set(m.set, at) ==> value_at(home_row(m, e)(row), at) == value_at(row, at),
{
    let more = home_cells(m, e, row);
    lemma_over(row, more, at);
    lemma_place_named(more, at);
    if is_set(m.set, at) {
        let k = choose|k: int| 0 <= k < m.set.len() && (#[trigger] m.set[k]).0@ == at;
        assert(more[k].0 == at);
        let j = place(more, at);
        assert(m.set[j].0@ == at);
        let name = name_at(m, j);
        assert(all_set_home(m.set, m.of, m.all, m.parts, m.nulls));
        assert(m.all.known.contains_key(name) && m.set[j].0@ == stored(m.all, name) && gives_home(
            m.set[j].1,
            m.of,
            m.parts,
            m.nulls,
            name,
        ));
        assert(more[j].1 == value_to(m, e, row, name));
    } else if holds(more, at) {
        assert(m.set[place(more, at)].0@ == at);
    }
}

/// The row has each column where the union has it.
#[verifier::spinoff_prover]
proof fn lemma_home_united(m: Home, e: Env, row: Record)
    requires
        is_home(m),
        tidy_row(m.of, row),
    ensures
        row_united(m.of, row, m.all, nulled_names(m.parts, m.nulls, e), home_row(m, e)(row)),
{
    let names = nulled_names(m.parts, m.nulls, e);
    let out = home_row(m, e)(row);
    let i = choose|i: int| 0 <= i < m.parts.len() && #[trigger] m.parts[i] == m.of;
    assert(apart(m.parts[i]));
    lemma_joined_unites(m.parts, m.nulls, m.all);
    assert forall|name: Text| #[trigger]
        cell(m.all, out, name) == if may_have(m.of, name) && !names.contains(name) {
            cell(m.of, row, name)
        } else {
            Value::Missing
        } by {
        let at = stored(m.all, name);
        lemma_home_at(m, e, row, at);
        lemma_place_of(m.parts, m.nulls, m.all, name);
        lemma_flat_reads(row, stored(m.of, name));
        lemma_one_one(value_at(row, stored(m.of, name)));
        let named = m.all.known.contains_key(name);
        assert(is_named(m.parts[i], name) ==> named);
        if is_set(m.set, at) {
            let n = choose|n: Text| #[trigger]
                m.all.known.contains_key(n) && stored(m.all, n) == at && (may_have(m.of, n)
                    || m.nulls && two_types(m.parts, n)) && value_at(out, at) == value_to(
                    m,
                    e,
                    row,
                    n,
                );
            assert(n == name);
            lemma_nulled_has(m.parts, m.nulls, e, name);
            assert(names.contains(name) == is_nulled(m.parts, m.nulls, e, name));
        } else if named {
            assert(rests(m.of, m.all, m.parts, m.nulls, name));
            if !may_have(m.of, name) {
                assert(!stored_by_all(m.parts, name, at));
                assert(!known_to(m.of, name));
                assert(value_at(row, doubled(name)) is Missing);
            }
        } else {
            assert(!names.contains(name));
            assert(!is_named(m.of, name));
            if !may_have(m.of, name) {
                assert(!known_to(m.of, name));
                assert(value_at(row, doubled(name)) is Missing);
            }
        }
    }
}

/// The row is tidy to the union, and no column holds a list of which no part says so.
#[verifier::spinoff_prover]
proof fn lemma_home_tidy(m: Home, t: Told, e: Env, row: Record)
    requires
        is_home(m),
        tidy_row(m.of, row),
    ensures
        tidy_row(m.all, home_row(m, e)(row)),
        singles_hold(asked(t, m.of, row)) ==> singles_hold(
            asked(t, m.all, home_row(m, e)(row)),
        ),
{
    let out = home_row(m, e)(row);
    let names = nulled_names(m.parts, m.nulls, e);
    let more = home_cells(m, e, row);
    let i = choose|i: int| 0 <= i < m.parts.len() && #[trigger] m.parts[i] == m.of;
    assert(apart(m.parts[i]));
    lemma_joined_unites(m.parts, m.nulls, m.all);
    lemma_home_united(m, e, row);
    assert forall|k: int| 0 <= k < more.len() implies flat(
        (#[trigger] more[k]).1,
    ) by {
        let at = stored(m.of, name_at(m, k));
        lemma_flat_reads(row, at);
        lemma_one_flat(value_at(row, at));
    }
    lemma_over_flat(row, more);
    assert(no_other(m.all, out)) by {
        assert forall|name: Text|
            !known_to(m.all, name) || stored(m.all, name) != doubled(name) implies value_at(
            out,
            #[trigger] doubled(name),
        ) is Missing by {
            lemma_home_at(m, e, row, doubled(name));
            lemma_place_of(m.parts, m.nulls, m.all, name);
            if is_set(m.set, doubled(name)) {
                let n = choose|n: Text| #[trigger]
                    m.all.known.contains_key(n) && stored(m.all, n) == doubled(name);
                lemma_place_of(m.parts, m.nulls, m.all, n);
                lemma_stored_kinds(m.all, n);
                lemma_stored_kinds(m.all, name);
                lemma_doubled_one(n, name);
            }
            if known_to(m.all, name) {
                assert(stored_by_all(m.parts, name, stored(m.all, name)));
                assert(stored(m.parts[i], name) != doubled(name));
            } else {
                assert(!m.parts[i].open);
                assert(!is_named(m.parts[i], name));
            }
        }
    }
    assert(unmarked(out)) by {
        assert forall|c: Text| marked(c) implies #[trigger] value_at(out, c) is Missing by {
            lemma_home_at(m, e, row, c);
            lemma_mark_begins(c);
            if is_set(m.set, c) {
                let n = choose|n: Text| #[trigger]
                    m.all.known.contains_key(n) && stored(m.all, n) == c && value_at(out, c)
                        == value_to(m, e, row, n);
                lemma_place_of(m.parts, m.nulls, m.all, n);
                lemma_stored_kinds(m.all, n);
                assert(stored(m.parts[i], n) == c);
                lemma_flat_reads(row, c);
            }
        }
    }
    if singles_hold(asked(t, m.of, row)) {
        let (q, r) = (asked(t, m.of, row), asked(t, m.all, out));
        assert forall|name: Text| said_single(m.all, name) implies !(#[trigger] meaning::read(
            r,
            name,
        ) is List) by {
            lemma_flat_reads(out, stored(m.all, name));
            lemma_flat_reads(row, stored(m.of, name));
            assert(part_single(m.all, name));
            assert(meaning::read(r, name) == cell(m.all, out, name));
            if may_have(m.of, name) && !names.contains(name) {
                assert(may_have(m.parts[i], name));
                assert(part_single(m.parts[i], name));
                assert(said_single(m.of, name));
                assert(meaning::read(q, name) == cell(m.of, row, name));
            }
        }
    }
}

// The plan of one part -----------------------------------------------------------------
/// Whether a table is that of a part with its columns where the union has them.
pub(super) open spec fn united_from(
    p: Part,
    all: Columns,
    names: Set<Text>,
    rows: Table,
    f: Flow,
) -> bool {
    let from = Flow { cols: p.cols, rows, series: p.series };
    (p.may)(from) && table_united(from, all, names, f.rows)
}

/// The tables that a part may give, so.
pub(super) open spec fn home_may(p: Part, all: Columns, names: Set<Text>) -> spec_fn(Flow) -> bool {
    |f: Flow| exists|rows: Table| #[trigger] united_from(p, all, names, rows, f)
}

/// The `map` over a part makes each row so.
#[verifier::spinoff_prover]
proof fn lemma_home_remakes(m: Home, input: Json, node: Json, h: How)
    requires
        is_home(m),
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(m.set))]),
    ensures
        remakes(input, node, h, home_row(m, h.t.env)),
{
    hide(is_nulled);
    reveal(remakes);
    let made = home_row(m, h.t.env);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] is_remade(p, w, at, input, made) by {
        lemma_map_names(input, each_pair(m.set), node, p);
        let (q, sets, listed) = (*p->Map_input, p->Map_set, each_pair(m.set)->List_0);
        let (keep, drop) = (p->Map_keep, p->Map_drop);
        assert(w.env == h.t.env);
        let values = |row: Record|
            Seq::new(m.set.len(), |k: int| value_to(m, h.t.env, row, name_at(m, k)));
        assert(listed.len() == m.set.len());
        assert forall|k: int| 0 <= k < sets.len() implies (#[trigger] sets[k]).0 == m.set[k].0@
            && says_term(m.set[k].1.formal(), sets[k].1) by {
            assert(listed[k] == pair(m.set[k]));
        }
        assert forall|here: Scope, k: int|
            crate::told::rows::within(here, at) && 0 <= k < sets.len() implies #[trigger] crate::told::gives(
            w,
            sets[k].1,
            here,
            values(here.row)[k],
        ) by {
            let name = name_at(m, k);
            assert(m.set[k].0@ == stored(m.all, name) && gives_home(
                m.set[k].1,
                m.of,
                m.parts,
                m.nulls,
                name,
            ));
            assert(worth(w, m.set[k].1, here, value_to(m, w.env, here.row, name)));
            assert(says_term(m.set[k].1.formal(), sets[k].1));
        }
        crate::told::rows::lemma_map_on(w, p, at, values, |row: Record| true);
        if let Ok(rows) = table(w, q, at.part(0)) {
            let out = table(w, p, at)->Ok_0;
            let to = rows.map_values(remade_tuple(made));
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] out[i] == to[i] by {
                let row = rows[i].row;
                lemma_stays(row, keep, drop);
                assert(Seq::new(sets.len(), |k: int| (sets[k].0, values(row)[k])) =~= home_cells(
                    m,
                    h.t.env,
                    row,
                ));
            }
            assert(out =~= to);
        }
    }
}

/// The plan of a part with its columns where the union has them gives the part's rows so.
#[verifier::spinoff_prover]
proof fn lemma_part_home(m: Home, input: Json, node: Json, h: How, p: Part)
    requires
        is_home(m),
        p.cols == m.of,
        if m.set.len() == 0 {
            node == input
        } else {
            is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(m.set))])
        },
        gives(input, h, p.cols, p.series, p.may),
        tidy(input, h, p.cols),
    ensures
        gives(
            node,
            h,
            m.all,
            p.series,
            home_may(p, m.all, nulled_names(m.parts, m.nulls, h.t.env)),
        ),
        tidy(node, h, m.all),
{
    hide(tidy_row);
    hide(singles_hold);
    hide(is_home);
    hide(row_united);
    let e = h.t.env;
    let names = nulled_names(m.parts, m.nulls, e);
    let made = home_row(m, e);
    if m.set.len() == 0 {
        lemma_same_remakes(input, h);
        reveal(remakes);
        assert forall|row: Record| #[trigger] made(row) == same_row()(row) by {
            assert(home_cells(m, e, row) =~= Seq::empty());
        }
        assert(remade_tuple(made) =~= remade_tuple(same_row()));
        assert(remakes(input, node, h, made)) by {
            assert forall|q: means::Plan, w: World, at: Scope|
                says_plan(node, q) && is_read(h, w) implies #[trigger] is_remade(
                q,
                w,
                at,
                input,
                made,
            ) by {
                assert(is_remade(q, w, at, input, same_row()));
            }
        }
    } else {
        lemma_home_remakes(m, input, node, h);
    }
    assert(apart(m.all)) by {
        reveal(is_home);
        lemma_joined_unites(m.parts, m.nulls, m.all);
    }
    assert forall|row: Record| #[trigger] tidy_row(p.cols, row) implies tidy_row(
        m.all,
        made(row),
    ) by {
        lemma_home_tidy(m, h.t, e, row);
    }
    lemma_tidy_remade(input, node, made, h, p.cols, m.all);
    reveal(gives);
    reveal(tidy);
    reveal(remakes);
    assert forall|q: means::Plan, w: World, at: Scope|
        says_plan(node, q) && is_read(h, w) implies #[trigger] gives_so(
        q,
        h,
        w,
        at,
        m.all,
        p.series,
        home_may(p, m.all, names),
    ) by {
        assert(is_remade(q, w, at, input, made));
        let (x, there) = choose|x: means::Plan, there: Scope|
            says_plan(input, x) && table(w, q, at) == match #[trigger] table(w, x, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        assert(gives_so(x, h, w, there, p.cols, p.series, p.may));
        let rows = table(w, x, there)->Ok_0;
        let out = rows.map_values(remade_tuple(made));
        assert forall|k: int| 0 <= k < out.len() implies (#[trigger] out[k]).behind
            == rows[k].behind && row_united(p.cols, rows[k].row, m.all, names, out[k].row)
            && singles_hold(asked(h.t, m.all, out[k].row)) by {
            assert(tidy_row(p.cols, rows[k].row));
            assert(singles_hold(asked(h.t, p.cols, rows[k].row)));
            lemma_home_united(m, e, rows[k].row);
            lemma_home_tidy(m, h.t, e, rows[k].row);
        }
        assert(united_from(
            p,
            m.all,
            names,
            rows,
            Flow { cols: m.all, rows: out, series: p.series },
        ));
    }
}

// The union ----------------------------------------------------------------------------
/// The rows of each part, one part after the other, each with its columns where the union
/// has them.
pub(super) open spec fn united_may(parts: Seq<Part>, all: Columns, nulls: bool) -> spec_fn(
    Flow,
) -> bool {
    |f: Flow|
        exists|subs: Seq<Flow>, names: Set<Text>, tables: Seq<Table>|
            {
                &&& one_of_each(parts, subs)
                &&& may_null(cols_in(parts), nulls, names)
                &&& #[trigger] all_united(subs, all, names, tables)
                &&& f.rows == tables.flatten()
            }
}

/// **The union of some parts.** Its plan gives the rows of each, with the columns that the
/// meaning says a union has ([`unites`]), and is tidy.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_unions_give(
    inputs: Seq<(Plan, expr::Env)>,
    all: Columns,
    nulls: bool,
    r: Json,
    h: How,
    parts: Seq<Part>,
    series: bool,
)
    requires
        unions(inputs, all, nulls, r),
        inputs.len() == parts.len(),
        parts.len() > 0,
        forall|i: int|
            0 <= i < parts.len() ==> {
                &&& (#[trigger] parts[i]).cols == cols_each(inputs)[i]
                &&& gives(
                    plans_each(inputs)[i].formal(),
                    h,
                    parts[i].cols,
                    parts[i].series,
                    parts[i].may,
                )
                &&& tidy(plans_each(inputs)[i].formal(), h, parts[i].cols)
            },
        parts.len() == 1 ==> series == parts[0].series,
    ensures
        unites(cols_in(parts), nulls, all),
        gives(r, h, all, series, united_may(parts, all, nulls)),
        tidy(r, h, all),
{
    hide(joins_columns);
    hide(sets_homes);
    hide(table_united);
    let of = cols_in(parts);
    assert(cols_each(inputs) =~= of) by {
        assert forall|i: int| 0 <= i < parts.len() implies #[trigger] cols_each(inputs)[i] == of[i] by {
            assert(parts[i].cols == cols_each(inputs)[i]);
        }
    }
    assert forall|i: int| 0 <= i < of.len() implies apart(#[trigger] of[i]) by {
        assert(tidy(plans_each(inputs)[i].formal(), h, parts[i].cols));
        reveal(tidy);
    }
    lemma_joined_unites(of, nulls, all);
    let names = nulled_names(of, nulls, h.t.env);
    lemma_nulled_names(of, nulls, h.t.env);
    let plans = choose|plans: Seq<Plan>| #[trigger]
        all_home(inputs, plans, all, nulls) && if inputs.len() == 1 {
            r == plans[0].formal()
        } else {
            is_node(r, "union"@, seq![("inputs"@, each(plans))])
        };
    let homes = Seq::new(
        parts.len(),
        |i: int|
            Part { cols: all, series: parts[i].series, may: home_may(parts[i], all, names) },
    );
    assert forall|i: int| 0 <= i < parts.len() implies gives(
        (#[trigger] plans[i]).formal(),
        h,
        all,
        parts[i].series,
        home_may(parts[i], all, names),
    ) && tidy(plans[i].formal(), h, all) by {
        let input = plans_each(inputs)[i].formal();
        assert(of[i] == parts[i].cols);
        assert(moves_home(input, plans[i].formal(), of[i], all, of, nulls));
        let set = choose|set: Seq<(String, Term)>| #[trigger]
            sets_homes(set, of[i], all, of, nulls) && if set.len() == 0 {
                plans[i].formal() == input
            } else {
                is_node(plans[i].formal(), "map"@, seq![("input"@, input), ("set"@, each_pair(set))])
            };
        let m = Home { set, of: of[i], all, parts: of, nulls };
        assert(is_home(m)) by {
            assert(m.parts[i] == m.of);
        }
        lemma_part_home(m, input, plans[i].formal(), h, parts[i]);
    }
    let whole = united_may(parts, all, nulls);
    if parts.len() == 1 {
        assert forall|f: Flow|
            f.cols == all && f.series == series && home_may(parts[0], all, names)(
                f,
            ) implies #[trigger] whole(f) by {
            lemma_homes_united(parts, all, nulls, names, seq![f]);
            lemma_one_table(f.rows);
            assert(seq![f].map_values(|f: Flow| f.rows) =~= seq![f.rows]);
        }
        lemma_gives_weaker(r, h, all, series, home_may(parts[0], all, names), whole);
    } else {
        assert forall|i: int| 0 <= i < homes.len() implies alike((#[trigger] homes[i]).cols, all)
            && gives(plans[i].formal(), h, homes[i].cols, homes[i].series, homes[i].may) by {
            assert(tidy(plans[i].formal(), h, all));
        }
        lemma_gives_union(r, plans, h, homes, all, series);
        assert(tidy(r, h, all));
        assert forall|f: Flow|
            f.cols == all && f.series == series && rows_of_each(homes)(
                f,
            ) implies #[trigger] whole(f) by {
            let subs = choose|subs: Seq<Flow>| #[trigger]
                one_of_each(homes, subs) && f.rows == all_rows(subs);
            assert forall|i: int| 0 <= i < parts.len() implies home_may(parts[i], all, names)(
                #[trigger] subs[i],
            ) by {
                assert((homes[i].may)(subs[i]));
            }
            lemma_homes_united(parts, all, nulls, names, subs);
        }
        lemma_gives_weaker(r, h, all, series, rows_of_each(homes), whole);
    }
}

/// The rows of one table.
proof fn lemma_one_table(rows: Table)
    ensures
        seq![rows].flatten() == rows,
{
    seq![rows].lemma_flatten_one_element();
}

/// Tables of the parts, each with its columns where the union has them, are of ones that the
/// parts give.
proof fn lemma_homes_united(
    parts: Seq<Part>,
    all: Columns,
    nulls: bool,
    names: Set<Text>,
    given: Seq<Flow>,
)
    requires
        given.len() == parts.len(),
        may_null(cols_in(parts), nulls, names),
        forall|i: int|
            0 <= i < parts.len() ==> home_may(parts[i], all, names)(#[trigger] given[i]),
    ensures
        forall|f: Flow|
            f.rows == given.map_values(|f: Flow| f.rows).flatten() ==> #[trigger] united_may(
                parts,
                all,
                nulls,
            )(f),
{
    let tables = given.map_values(|f: Flow| f.rows);
    let subs = Seq::new(
        parts.len(),
        |i: int|
            Flow {
                cols: parts[i].cols,
                rows: choose|rows: Table| #[trigger]
                    united_from(parts[i], all, names, rows, given[i]),
                series: parts[i].series,
            },
    );
    assert forall|i: int| 0 <= i < parts.len() implies (parts[i].may)(#[trigger] subs[i])
        && table_united(subs[i], all, names, tables[i]) by {
        assert(home_may(parts[i], all, names)(given[i]));
        assert(united_from(parts[i], all, names, subs[i].rows, given[i]));
    }
    assert(one_of_each(parts, subs));
    assert(all_united(subs, all, names, tables));
}

} // verus!
