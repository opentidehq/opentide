//! `fill`: "the input, and one row for every point that a combination of
//! `keys` in the input has no row for" (specs/mir.md, "Plans").

#[cfg(verus_keep_ghost)]
use crate::held::{all_held, lemma_opens, lemma_plan};
#[cfg(verus_keep_ghost)]
use opentide_semantics::part::{Part, plan};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{
    Fate, Scope as Sees, Stop, Table, Tuple, both as formal_both, each_row, taken, taken_if,
};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::fill_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::extends;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::{as_keys, different_keys, set as formal_set};
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, sets, table as formal_table, term as formal_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{self, points};
#[cfg(verus_keep_ghost)]
use opentide_semantics::reading::each_row_same;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value as Means, key, one as one_of, over, value_at, with,
};
use opentide_semantics::words::OnEmpty;

use crate::behind::Behind;
use crate::columns::own_value;
use crate::constant::set;
use crate::family;
#[cfg(verus_keep_ghost)]
use crate::family::{Family, agrees, gives, is_here, lemma_joined};
use crate::given::{Ended, Lacks, Row};
#[cfg(verus_keep_ghost)]
use crate::given::{given_by, lemma_open_both};
use crate::grid::{count, point};
#[cfg(verus_keep_ghost)]
use crate::keyed::lists_of;
use crate::keyed::{again, once_each, one, same_keys};
use crate::module::Plan;
use crate::option::{amount_above, word_if};
use crate::plans::table;
#[cfg(verus_keep_ghost)]
use crate::plans::{Node, after_dropped, is_beside, is_table, lemma_beside, makes};
use crate::rows;
#[cfg(verus_keep_ghost)]
use crate::rows::{lemma_no_rows, rows_give, to_table};
#[cfg(verus_keep_ghost)]
use crate::scope::suits;
use crate::scope::{Here, Scope};
use crate::size::hold_values;
use crate::stand::same_key;
use crate::stirred::row_set;
#[cfg(verus_keep_ghost)]
use crate::stirred::to_row;
use crate::table::{Line, lay};
#[cfg(verus_keep_ghost)]
use crate::table::{line_of, lines_of, paired};
use crate::terms::term;
#[cfg(verus_keep_ghost)]
use crate::terms::to_value;
use crate::value::Value;
#[cfg(verus_keep_ghost)]
use crate::value::{record_of, value_of, values_of};
#[cfg(verus_keep_ghost)]
use crate::view::{amount_of, columns_of, module_of, names_of, plan_of, term_of};
use crate::work::compare_key;

/// The points of a `fill`.
#[verus_verify]
struct Grid {
    /// The first.
    from: Value,
    /// How far apart they are.
    step: Value,
    /// How many there are.
    many: u64,
}

verus! {

/// What the added rows of a `fill` hold, to the definition.
#[cfg(verus_keep_ghost)]
ghost struct Fills {
    /// The columns whose combinations are filled.
    names: Seq<Text>,
    /// The column of the points.
    axis: Text,
    /// The columns it sets.
    set: Seq<(Text, means::Term)>,
}

/// That, of a node.
spec fn fills_of(p: Plan) -> Fills {
    match p {
        Plan::Fill { keys, axis, set, .. } => Fills {
            names: names_of(keys),
            axis: axis@,
            set: columns_of(set),
        },
        _ => arbitrary(),
    }
}

/// The values of some columns of a row.
spec fn combination(names: Seq<Text>, row: Record) -> Seq<Means> {
    names.map_values(|n: Text| value_at(row, n))
}

/// Those of every row.
spec fn combinations(names: Seq<Text>, table: Table) -> Seq<Seq<Means>> {
    table.map_values(|t: Tuple| combination(names, t.row))
}

/// The combinations that are filled.
spec fn filled_ones(names: Seq<Text>, table: Table, on_empty: Option<OnEmpty>) -> Seq<Seq<Means>> {
    if table.len() == 0 && names.len() == 0 && on_empty == Some(OnEmpty::Row) {
        seq![Seq::empty()]
    } else {
        different_keys(combinations(names, table))
    }
}

/// Whether a combination has a row for a point.
#[verifier::opaque]
spec fn covered(of: Fills, table: Table, own: Seq<Means>, at: Means) -> bool {
    exists|i: int|
        0 <= i < table.len() && as_keys(combination(of.names, (#[trigger] table[i]).row))
            == as_keys(own) && key(value_at(table[i].row, of.axis)) == key(at)
}

/// Whether one of some values is this one as a key.
#[verifier::opaque]
spec fn has(all: Seq<Means>, at: Means) -> bool {
    exists|i: int| 0 <= i < all.len() && key(#[trigger] all[i]) == key(at)
}

/// The row of a point, before what is set.
spec fn point_row(of: Fills, own: Seq<Means>, at: Means) -> Record {
    with(over(Seq::empty(), paired(of.names, own)), of.axis, at)
}

/// The row added for a point: one, or none.
spec fn added(
    f: World,
    of: Fills,
    table: Table,
    own: Seq<Means>,
    at: Means,
    k: int,
    s: Sees,
) -> Fate<Table> {
    if covered(of, table, own, at) {
        Ok(Seq::empty())
    } else {
        let row = point_row(of, own, at);
        match formal_set(row, sets(f, of.set), s.on(k as nat, row)) {
            Err(stop) => Err(stop),
            Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
        }
    }
}

/// Those of every point.
spec fn of_points(of: Fills, table: Table, own: Seq<Means>, from: Means, step: Means) -> Family<
    Table,
> {
    |f: World, s: Sees| |k: int| added(f, of, table, own, nodes::point(from, step, k), k, s)
}

/// Those of every combination.
spec fn of_combinations(
    of: Fills,
    table: Table,
    all: Seq<Seq<Means>>,
    (from, step, many): (Means, Means, nat),
) -> Family<Table> {
    |f: World, s: Sees|
        |c: int| each_row(many, of_points(of, table, all[c], from, step)(f, s.part(c as nat)))
}

/// `fill`, between two values.
spec fn between(p: Plan, table: Table, f: World, from: Means, to: Means, s: Sees) -> Fate<Table> {
    match p {
        Plan::Fill { step, on_empty, .. } => nodes::fill(
            table,
            fills_of(p).names,
            fills_of(p).axis,
            from,
            to,
            taken(f.env, amount_of(step)),
            sets(f, fills_of(p).set),
            taken_if(f.env, crate::option::chosen_if(on_empty)),
            s.part(9).part(2),
        ),
        _ => arbitrary(),
    }
}

/// What stands beside the input of a `fill`: the values it goes from and to.
spec fn fill_beside(p: Plan) -> spec_fn(World, Sees) -> Fate<(Means, Means)> {
    |f: World, s: Sees|
        match p {
            Plan::Fill { from, to, .. } => formal_both(
                formal_term(f, term_of(from), s.part(9).part(0)),
                formal_term(f, term_of(to), s.part(9).part(1)),
            ),
            _ => arbitrary(),
        }
}

/// `fill`.
spec fn fill_node(p: Plan) -> Node {
    |rows: Table|
        |f: World, s: Sees|
            match p {
                Plan::Fill { .. } => match fill_beside(p)(f, s) {
                    Err(stop) => Err(stop),
                    Ok((from, to)) => between(p, rows, f, from, to, s),
                },
                _ => arbitrary(),
            }
}

/// It is one.
#[verifier::spinoff_prover]
proof fn lemma_fill_node(w: Here, at: Scope, p: Plan)
    ensures
        p matches Plan::Fill { input, .. } ==> is_beside(
            w,
            at,
            plan_of(p),
            plan_of(*input),
            fill_beside(p),
            fill_node(p),
        ),
{
    if let Plan::Fill { input, .. } = p {
        assert forall|f: World, s: Sees| is_here(w, at, f, s) implies #[trigger] formal_table(
            f,
            plan_of(p),
            s,
        ) == match formal_table(f, plan_of(*input), s.part(0)) {
            Err(Stop::Row) => after_dropped(fill_beside(p)(f, s)),
            Err(stop) => Err(stop),
            Ok(rows) => fill_node(p)(rows)(f, s),
        } by {
            fill_is(f, plan_of(p), s);
        }
    }
}

/// The rows added, combination by combination.
spec fn all_added(p: Plan, table: Table, f: World, from: Means, to: Means, s: Sees) -> Fate<Table> {
    match p {
        Plan::Fill { step, on_empty, .. } => {
            let all = filled_ones(
                fills_of(p).names,
                table,
                taken_if(f.env, crate::option::chosen_if(on_empty)),
            );
            let (from, to, step) = (
                one_of(from),
                one_of(to),
                one_of(taken(f.env, amount_of(step))),
            );
            each_row(
                all.len(),
                of_combinations(
                    fills_of(p),
                    table,
                    all,
                    (from, step, points(from, to, step).len()),
                )(f, s.part(9).part(2)),
            )
        },
        _ => arbitrary(),
    }
}

/// Its rows are those of the input and those added.
#[verifier::spinoff_prover]
proof fn lemma_fill(f: World, p: Plan, table: Table, from: Means, to: Means, s0: Sees)
    requires
        p is Fill,
    ensures
        between(p, table, f, from, to, s0) == match all_added(p, table, f, from, to, s0) {
            Err(stop) => Err(stop),
            Ok(more) => Ok(table + more),
        },
{
    reveal(nodes::fill);
    reveal(covered);
    broadcast use each_row_same;

    if let Plan::Fill { step, on_empty, .. } = p {
        let at = s0.part(9).part(2);
        let (names, axis) = (fills_of(p).names, fills_of(p).axis);
        let own_sets = sets(f, fills_of(p).set);
        let on = taken_if(f.env, crate::option::chosen_if(on_empty));
        let combo = |t: Tuple| names.map_values(|n: Text| value_at(t.row, n));
        assert(table.map_values(combo) =~= combinations(names, table));
        let all = filled_ones(names, table, on);
        let (from, to, step) = (one_of(from), one_of(to), one_of(taken(f.env, amount_of(step))));
        let grid = points(from, to, step);
        let theirs = |c: int|
            each_row(
                grid.len(),
                |k: int|
                    if exists|i: int|
                        0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(
                            all[c],
                        ) && key(value_at(table[i].row, axis)) == key(grid[k]) {
                        Ok(Seq::empty())
                    } else {
                        let row = with(
                            over(
                                Seq::empty(),
                                Seq::new(names.len(), |n: int| (names[n], all[c][n])),
                            ),
                            axis,
                            grid[k],
                        );
                        match formal_set(row, own_sets, at.part(c as nat).on(k as nat, row)) {
                            Err(stop) => Err(stop),
                            Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                        }
                    },
            );
        let ours = of_combinations(fills_of(p), table, all, (from, step, grid.len()))(f, at);
        assert forall|c: int| 0 <= c < all.len() implies #[trigger] theirs(c) == ours(c) by {
            let inner = of_points(fills_of(p), table, all[c], from, step)(f, at.part(c as nat));
            let other = |k: int|
                if exists|i: int|
                    0 <= i < table.len() && as_keys(combo(#[trigger] table[i])) == as_keys(all[c])
                        && key(value_at(table[i].row, axis)) == key(grid[k]) {
                    Ok(Seq::empty())
                } else {
                    let row = with(
                        over(Seq::empty(), Seq::new(names.len(), |n: int| (names[n], all[c][n]))),
                        axis,
                        grid[k],
                    );
                    match formal_set(row, own_sets, at.part(c as nat).on(k as nat, row)) {
                        Err(stop) => Err(stop),
                        Ok(row) => Ok(seq![Tuple { row, behind: Set::empty() }]),
                    }
                };
            assert forall|k: int| 0 <= k < grid.len() implies #[trigger] other(k) == inner(k) by {
                assert(grid[k] == nodes::point(from, step, k));
                assert(Seq::new(names.len(), |n: int| (names[n], all[c][n])) =~= paired(
                    names,
                    all[c],
                ));
                assert forall|i: int| 0 <= i < table.len() implies combo(#[trigger] table[i])
                    == combination(names, table[i].row) by {}
            }
            assert(each_row(grid.len(), other) == each_row(grid.len(), inner));
        }
        assert(each_row(all.len(), theirs) == each_row(all.len(), ours));
    }
}

/// Whether every one of some keys has this many values.
spec fn long(all: Seq<Seq<Means>>, n: nat) -> bool {
    forall|i: int| 0 <= i < all.len() ==> (#[trigger] all[i]).len() == n
}

/// Taken once each, they still do.
proof fn lemma_long(all: Seq<Seq<Means>>, n: nat)
    requires
        long(all, n),
    ensures
        long(different_keys(all), n),
    decreases all.len(),
{
    if all.len() > 0 {
        assert forall|i: int| 0 <= i < all.drop_last().len() implies (
        #[trigger] all.drop_last()[i]).len() == n by {
            assert(all.drop_last()[i] == all[i]);
        }
        lemma_long(all.drop_last(), n);
        assert(all.last() == all[all.len() - 1]);
    }
}

/// One row more, that is of the combination or is not.
proof fn lemma_covered(
    of: Fills,
    table: Table,
    own: Seq<Means>,
    k: int,
    was: Seq<Means>,
    now: Seq<Means>,
)
    requires
        0 <= k < table.len(),
        now == if as_keys(combination(of.names, table[k].row)) == as_keys(own) {
            was.push(value_at(table[k].row, of.axis))
        } else {
            was
        },
        forall|at: Means| #[trigger] has(was, at) == covered(of, table.take(k), own, at),
    ensures
        forall|at: Means| #[trigger] has(now, at) == covered(of, table.take(k + 1), own, at),
{
    reveal(has);
    reveal(covered);
    let is = as_keys(combination(of.names, table[k].row)) == as_keys(own);
    let last = value_at(table[k].row, of.axis);
    assert forall|at: Means| #[trigger] has(now, at) == covered(of, table.take(k + 1), own, at) by {
        let before = has(was, at);
        assert(before == covered(of, table.take(k), own, at));
        assert(table.take(k + 1)[k] == table[k]);
        if before {
            let i = choose|i: int| 0 <= i < was.len() && key(#[trigger] was[i]) == key(at);
            assert(now[i] == was[i]);
            let j = choose|i: int|
                0 <= i < k && as_keys(combination(of.names, (#[trigger] table.take(k)[i]).row))
                    == as_keys(own) && key(value_at(table.take(k)[i].row, of.axis)) == key(at);
            assert(table.take(k + 1)[j] == table.take(k)[j]);
        } else if is && key(last) == key(at) {
            assert(now[was.len() as int] == last);
        } else {
            assert forall|i: int| 0 <= i < now.len() implies key(#[trigger] now[i]) != key(at) by {
                if i < was.len() {
                    assert(now[i] == was[i]);
                }
            }
            assert forall|i: int| 0 <= i < k + 1 implies !(as_keys(
                combination(of.names, (#[trigger] table.take(k + 1)[i]).row),
            ) == as_keys(own) && key(value_at(table.take(k + 1)[i].row, of.axis)) == key(at)) by {
                if i < k {
                    assert(table.take(k + 1)[i] == table.take(k)[i]);
                }
            }
        }
    }
}

} // verus!

/// The values of some columns of a row.
#[verus_spec(r =>
    ensures
        values_of(r) == combination(names_of(*names), record_of(*row)),
)]
fn combined(names: &Vec<String>, row: &Row) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::with_capacity(names.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= names@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> value_of(#[trigger] out@[k]) == value_at(
                record_of(*row),
                names@[k]@,
            ),
        decreases names@.len() - i,
    ))]
    while i < names.len() {
        out.push(own_value(row, names[i].as_str()));
        i += 1;
    }
    proof! { assert(values_of(out) =~= combination(names_of(*names), record_of(*row))); }
    out
}

/// Those of every row.
#[verus_spec(r =>
    ensures
        lists_of(r@) == combinations(names_of(*names), lines_of(table@)),
)]
fn all_combined(names: &Vec<String>, table: &Vec<Line>) -> Vec<Vec<Value>> {
    let mut out: Vec<Vec<Value>> = Vec::with_capacity(table.len());
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= table@.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> values_of(#[trigger] out@[k]) == combination(
                names_of(*names),
                record_of(*table@[k].row),
            ),
        decreases table@.len() - i,
    ))]
    while i < table.len() {
        out.push(combined(names, &table[i].row));
        i += 1;
    }
    proof! { assert(lists_of(out@) =~= combinations(names_of(*names), lines_of(table@))); }
    out
}

/// The points that a combination has rows for.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        p is Fill,
        lists_of(found@) == combinations(fills_of(*p).names, lines_of(table@)),
    ensures
        forall|at: Means| #[trigger] has(values_of(r), at) == covered(
            fills_of(*p),
            lines_of(table@),
            values_of(*own),
            at,
        ),
)]
fn points_of(p: &Plan, table: &Vec<Line>, found: &Vec<Vec<Value>>, own: &Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    let Plan::Fill { axis, .. } = p else {
        return out;
    };
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = fills_of(*p);
        let ghost all = lines_of(table@);
    }
    proof! {
        assert(lists_of(found@).len() == all.len());
        assert forall|at: Means| #[trigger] has(values_of(out), at) == covered(
            of,
            all.take(0),
            values_of(*own),
            at,
        ) by {
            reveal(has);
            reveal(covered);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= table@.len(),
            found@.len() == table@.len(),
            all == lines_of(table@),
            of.axis == axis@,
            lists_of(found@) == combinations(of.names, all),
            forall|at: Means| #[trigger] has(values_of(out), at) == covered(
                of,
                all.take(i as int),
                values_of(*own),
                at,
            ),
        decreases table@.len() - i,
    ))]
    while i < table.len() {
        proof_decl! { let ghost was = values_of(out); }
        proof! {
            assert(all[i as int] == line_of(table@[i as int]));
            assert(lists_of(found@)[i as int] == values_of(found@[i as int]));
            assert(combinations(of.names, all)[i as int] == combination(
                of.names, all[i as int].row));
        }
        if same_keys(&found[i], own) {
            out.push(own_value(&table[i].row, axis.as_str()));
            proof! {
                assert(values_of(out) =~= was.push(value_at(all[i as int].row, of.axis)));
            }
        }
        proof! { lemma_covered(of, all, values_of(*own), i as int, was, values_of(out)); }
        i += 1;
    }
    proof! { assert(all.take(i as int) =~= all); }
    out
}

/// Whether one of some values is this one as a key.
#[verus_spec(r =>
    ensures
        r == has(values_of(*all), value_of(*at)),
)]
fn has_value(all: &Vec<Value>, at: &Value) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all@.len(),
            forall|k: int| 0 <= k < i ==> key(#[trigger] values_of(*all)[k]) != key(value_of(*at)),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(values_of(*all)[i as int] == value_of(all@[i as int])); }
        if same_key(&all[i], at) {
            proof! {
                reveal(has);
                assert(key(values_of(*all)[i as int]) == key(value_of(*at)));
            }
            return true;
        }
        i += 1;
    }
    proof! { reveal(has); }
    false
}

/// The row added for a point.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
        own@.len() == fills_of(*p).names.len(),
    ensures
        forall|f: World, s: Sees, table: Table, k: int| is_here(*w, at, f, s) && !covered(
            fills_of(*p),
            table,
            values_of(*own),
            value_of(*here),
        ) ==> agrees(
            *w,
            to_table(r),
            #[trigger] added(f, fills_of(*p), table, values_of(*own), value_of(*here), k, s),
        ),
    decreases w.left, *p, 1nat,
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn add_point(
    w: &Here<'_>,
    p: &Plan,
    own: &Vec<Value>,
    here: &Value,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Fill {
        keys,
        axis,
        set: more,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    hold_values(w.budget, own)?;
    let mut row: Row = Vec::new();
    proof! { assert(record_of(row) =~= Seq::empty()); }
    lay(&mut row, keys, own);
    set(&mut row, axis.clone(), again(here));
    let on = Scope { row: &row, ..at };
    let made = row_set(w, &row, more, on);
    proof_decl! {
        let ghost given = to_row(made);
        let ghost held = record_of(row);
        let ghost of = fills_of(*p);
    }
    proof! {
        assert(held == point_row(of, values_of(*own), value_of(*here)));
        assert forall|f: World, s: Sees, k: int| is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            #[trigger] formal_set(held, sets(f, of.set), s.on(k as nat, held)),
        ) by {
            assert(is_here(*w, on, f, s.on(k as nat, held)));
        }
    }
    let row = made?;
    let mut out: Vec<Line> = Vec::with_capacity(1);
    out.push(Line::new(row, Behind::none()));
    proof! { assert(lines_of(out@) =~= seq![line_of(out@[0])]); }
    Ok(out)
}

/// The rows added for a combination.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
        own@.len() == fills_of(*p).names.len(),
        lists_of(of_input.1@) == combinations(fills_of(*p).names, lines_of(of_input.0@)),
    ensures
        rows_give(
            *w,
            at,
            of_points(
                fills_of(*p),
                lines_of(of_input.0@),
                values_of(*own),
                value_of(grid.from),
                value_of(grid.step),
            ),
            grid.many as nat,
            to_table(r),
        ),
    decreases w.left, *p, 2nat,
)]
fn add_points(
    w: &Here<'_>,
    p: &Plan,
    of_input: (&Vec<Line>, &Vec<Vec<Value>>),
    own: &Vec<Value>,
    grid: &Grid,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    compare_key(w.budget, own, of_input.0.len())?;
    let there = points_of(p, of_input.0, of_input.1, own);
    let mut out: Vec<Line> = Vec::new();
    let mut k: u64 = 0;
    proof_decl! {
        let ghost of = fills_of(*p);
        let ghost lines = lines_of(of_input.0@);
        let ghost each_one = of_points(
            of, lines, values_of(*own), value_of(grid.from), value_of(grid.step));
        let ghost n = grid.many as nat;
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            k <= grid.many,
            n == grid.many,
            p is Fill,
            of == fills_of(*p),
            lines == lines_of(of_input.0@),
            own@.len() == of.names.len(),
            each_one == of_points(
                of, lines, values_of(*own), value_of(grid.from), value_of(grid.step)),
            forall|at: Means| #[trigger] has(values_of(there), at) == covered(
                of,
                lines,
                values_of(*own),
                at,
            ),
            rows_give(*w, at, each_one, k as nat, Ok(lines_of(out@))),
        decreases grid.many - k,
    ))]
    while k < grid.many {
        w.budget.make(1)?;
        w.budget.compare(there.len())?;
        let here = point(&grid.from, &grid.step, k);
        let made = if has_value(&there, &here) {
            Ok(Vec::new())
        } else {
            add_point(w, p, own, &here, at)
        };
        proof! {
            assert(has(values_of(there), value_of(here)) == covered(
                of, lines, values_of(*own), value_of(here)));
            if has(values_of(there), value_of(here)) {
                assert(to_table(made)->Ok_0 =~= Seq::empty());
            }
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(k as int),
            ) by {
                assert(each_one(f, s)(k as int) == added(
                    f, of, lines, values_of(*own), value_of(here), k as int, s));
            }
            assert(gives(*w, at, each_one, k as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(k as nat), Ghost(n) }
        rows::add_rows(&mut out, made)?;
        k += 1;
    }
    Ok(out)
}

/// The rows added for every combination.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
        long(lists_of(all@), fills_of(*p).names.len()),
        lists_of(of_input.1@) == combinations(fills_of(*p).names, lines_of(of_input.0@)),
    ensures
        rows_give(
            *w,
            at,
            of_combinations(
                fills_of(*p),
                lines_of(of_input.0@),
                lists_of(all@),
                (value_of(grid.from), value_of(grid.step), grid.many as nat),
            ),
            all@.len(),
            to_table(r),
        ),
    decreases w.left, *p, 3nat,
)]
fn add_all(
    w: &Here<'_>,
    p: &Plan,
    of_input: (&Vec<Line>, &Vec<Vec<Value>>),
    all: &Vec<Vec<Value>>,
    grid: &Grid,
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let mut out: Vec<Line> = Vec::new();
    let mut i: usize = 0;
    proof_decl! {
        let ghost of = fills_of(*p);
        let ghost lines = lines_of(of_input.0@);
        let ghost those = lists_of(all@);
        let ghost how = (value_of(grid.from), value_of(grid.step), grid.many as nat);
        let ghost each_one = of_combinations(of, lines, those, how);
        let ghost n = all@.len();
    }
    proof! {
        lemma_no_rows(*w, at, each_one);
        assert(lines_of(out@) =~= Seq::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all_held(*w, plan(plan_of(*p))),
            i <= all@.len(),
            n == all@.len(),
            p is Fill,
            of == fills_of(*p),
            lines == lines_of(of_input.0@),
            those == lists_of(all@),
            long(those, of.names.len()),
            lists_of(of_input.1@) == combinations(of.names, lines),
            how == (value_of(grid.from), value_of(grid.step), grid.many as nat),
            each_one == of_combinations(of, lines, those, how),
            rows_give(*w, at, each_one, i as nat, Ok(lines_of(out@))),
        decreases all@.len() - i,
    ))]
    while i < all.len() {
        proof! { assert(those[i as int] == values_of(all@[i as int])); }
        let made = add_points(w, p, of_input, &all[i], grid, at);
        proof! {
            assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                *w,
                to_table(made),
                #[trigger] each_one(f, s)(i as int),
            ) by {
                assert(is_here(*w, at, f, s.part(i as nat)));
            }
            assert(gives(*w, at, each_one, i as int, to_table(made)));
        }
        proof_with! { Ghost(*w), Ghost(at), Ghost(each_one), Ghost(i as nat), Ghost(n) }
        rows::add_rows(&mut out, made)?;
        i += 1;
    }
    Ok(out)
}

/// The combinations that are filled.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    with
        Ghost(names): Ghost<Seq<Text>>,
        Ghost(table): Ghost<Table>,
    requires
        lists_of(found@) == combinations(names, table),
        none == (names.len() == 0),
    ensures
        lists_of(r@) == filled_ones(names, table, on_empty),
        long(lists_of(r@), names.len()),
)]
#[expect(clippy::vec_init_then_push, reason = "`vec!` has no specification")]
fn to_fill(found: &Vec<Vec<Value>>, none: bool, on_empty: Option<OnEmpty>) -> Vec<Vec<Value>> {
    proof! { assert(lists_of(found@).len() == table.len()); }
    if found.is_empty() && none && matches!(on_empty, Some(OnEmpty::Row)) {
        let empty: Vec<Value> = Vec::new();
        let mut one: Vec<Vec<Value>> = Vec::with_capacity(1);
        proof! { assert(values_of(empty) =~= Seq::empty()); }
        one.push(empty);
        proof! { assert(lists_of(one@) =~= seq![Seq::empty()]); }
        return one;
    }
    proof! { lemma_long(combinations(names, table), names.len()); }
    once_each(found)
}

/// The rows added between two points.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_table(r),
            #[trigger] all_added(*p, lines_of(rows@), f, value_of(*from), value_of(*to), s),
        ),
    decreases w.left, *p, 4nat,
)]
fn added_rows(
    w: &Here<'_>,
    p: &Plan,
    rows: &Vec<Line>,
    (from, to): (&Value, &Value),
    at: Scope<'_>,
) -> Result<Vec<Line>, Ended> {
    let Plan::Fill {
        keys,
        step,
        on_empty,
        ..
    } = p
    else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! {
        lemma_opens(*w, Part::Plan(plan_of(*p)), Seq::empty());
        broadcast use lemma_open_both;
    }
    let step = amount_above(w.env, step)?;
    let on_empty = word_if(w.env, on_empty)?;
    let found = all_combined(keys, rows);
    proof_decl! {
        let ghost of = fills_of(*p);
        let ghost lines = lines_of(rows@);
    }
    proof_with! { Ghost(of.names), Ghost(lines) }
    let all = to_fill(&found, keys.is_empty(), on_empty);
    let many = count(one(from), one(to), one(&step))?;
    let grid = Grid {
        from: again(one(from)),
        step: again(one(&step)),
        many,
    };
    let r = add_all(w, p, (rows, &found), &all, &grid, at);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_table(r),
            #[trigger] all_added(*p, lines, f, value_of(*from), value_of(*to), s),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(2)));
            assert(extends(f.env, given_by(*w.env)));
            assert(agrees(
                *w,
                to_table(r),
                each_row(
                    all@.len(),
                    of_combinations(
                        of,
                        lines,
                        lists_of(all@),
                        (value_of(grid.from), value_of(grid.step), grid.many as nat),
                    )(f, s.part(9).part(2)),
                ),
            ));
        }
    }
    r
}

/// The values `fill` goes from and to. The second is computed also where the
/// first drops the row, since it may fail the run.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            to_ends(r),
            #[trigger] fill_beside(*p)(f, s),
        ),
    decreases w.left, *p, 4nat,
)]
fn fill_ends(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<(Value, Value), Ended> {
    let Plan::Fill { from, to, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    let first = term(w, from, at);
    proof_decl! { let ghost a = to_value(first); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            a,
            formal_term(f, term_of(*from), s.part(9).part(0)),
        ) by {
            assert(is_here(*w, at, f, s.part(9).part(0)));
        }
    }
    let first = match first {
        Ok(v) => Ok(v),
        Err(Ended::Row) => Err(Ended::Row),
        Err(why) => {
            proof! {
                assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
                    *w,
                    to_ends(Err(why)),
                    #[trigger] fill_beside(*p)(f, s),
                ) by {
                    assert(agrees(*w, a, formal_term(f, term_of(*from), s.part(9).part(0))));
                }
            }
            return Err(why);
        }
    };
    let last = term(w, to, at);
    proof_decl! { let ghost (a, b) = (to_value(first), to_value(last)); }
    let r = family::both(first, last);
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            to_ends(r),
            #[trigger] fill_beside(*p)(f, s),
        ) by {
            let x = formal_term(f, term_of(*from), s.part(9).part(0));
            let y = formal_term(f, term_of(*to), s.part(9).part(1));
            assert(is_here(*w, at, f, s.part(9).part(1)));
            assert(agrees(*w, a, x));
            assert(agrees(*w, b, y));
            lemma_joined(*w, a, b, x, y);
        }
    }
    r
}

verus! {

/// The two values, to the definition.
spec fn to_ends(r: Result<(Value, Value), Ended>) -> Result<(Means, Means), Ended> {
    match r {
        Ok((from, to)) => Ok((value_of(from), value_of(to))),
        Err(why) => Err(why),
    }
}

} // verus!

/// Why a `fill` whose input drops the row ends.
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
    ensures
        forall|f: World, s: Sees| is_here(*w, at, f, s) ==> agrees(
            *w,
            Err::<Table, Ended>(r),
            #[trigger] after_dropped(fill_beside(*p)(f, s)),
        ),
    decreases w.left, *p, 5nat,
)]
fn fill_dropped(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Ended {
    let ends = fill_ends(w, p, at);
    proof_decl! { let ghost given = to_ends(ends); }
    proof! {
        assert forall|f: World, s: Sees| #[trigger] is_here(*w, at, f, s) implies agrees(
            *w,
            given,
            fill_beside(*p)(f, s),
        ) by {}
    }
    match ends {
        Ok(_) => Ended::Row,
        Err(why) => why,
    }
}

/// The same, over the rows of the input.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
    ensures
        makes(*w, at, fill_node(*p), lines_of(rows@), r),
    decreases w.left, *p, 5nat,
)]
fn fill_made(w: &Here<'_>, p: &Plan, rows: Vec<Line>, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof_decl! { let ghost table = lines_of(rows@); }
    let (first, last) = fill_ends(w, p, at)?;
    let more = added_rows(w, p, &rows, (&first, &last), at);
    proof_decl! { let ghost given = to_table(more); }
    proof! {
        assert forall|f: World, s: Sees| is_here(*w, at, f, s) implies agrees(
            *w,
            match given {
                Ok(more) => Ok(table + more),
                Err(why) => Err(why),
            },
            #[trigger] fill_node(*p)(table)(f, s),
        ) by {
            lemma_fill(f, *p, table, value_of(first), value_of(last), s);
            assert(agrees(
                *w,
                given,
                all_added(*p, table, f, value_of(first), value_of(last), s),
            ));
        }
    }
    let mut more = more?;
    let mut rows = rows;
    proof! { assert(lines_of(rows@ + more@) =~= table + lines_of(more@)); }
    rows.append(&mut more);
    Ok(rows)
}

/// "The input, and one row for every point" that is not there.
#[verus_verify(spinoff_prover)]
#[verus_spec(r =>
    requires
        all_held(*w, plan(plan_of(*p))),
        p is Fill,
    ensures
        is_table(*w, at, plan_of(*p), r),
    decreases w.left, *p, 6nat,
)]
pub(crate) fn fill(w: &Here<'_>, p: &Plan, at: Scope<'_>) -> Result<Vec<Line>, Ended> {
    let Plan::Fill { input, .. } = p else {
        return Err(Ended::Lacks(Lacks::Module));
    };
    proof! { lemma_plan(module_of(*w.module), *p); }
    proof! { lemma_fill_node(*w, at, *p); }
    let rows = match table(w, input, at) {
        Ok(rows) => rows,
        Err(dropped) => {
            proof_decl! { let ghost found = Err::<Vec<Line>, Ended>(dropped); }
            let why = if matches!(dropped, Ended::Row) {
                fill_dropped(w, p, at)
            } else {
                dropped
            };
            proof! {
                lemma_beside(
                    *w, at, plan_of(*p), plan_of(**input), fill_beside(*p), fill_node(*p),
                    found, Err(why));
            }
            return Err(why);
        }
    };
    proof_decl! { let ghost found = rows; }
    let r = fill_made(w, p, rows, at);
    proof! {
        lemma_beside(
            *w, at, plan_of(*p), plan_of(**input), fill_beside(*p), fill_node(*p), Ok(found), r);
    }
    r
}
