//! What the row of a join has of the rows that it was made of.
//!
//! What is proved ([`lemma_joint_rows`]): the row of some picks has each column of each of its
//! variables' rows under that variable's name, as that row had it, in each placeholder's column
//! what the first of them has that has a value, and the events of all of them behind it. So it
//! has the value of every path that a query reads of each of its events
//! ([`lemma_joint_reads`]), which is what `fits` asks of it.
//!
//! Ghost only.

use opentide_semantics::env::{Tuple, behind};
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::nodes::paired;
use opentide_semantics::value::{
    Record, Text, Value, below, column, holds, one, over, place, value_at,
};
use opentide_semantics::words::Clash;
use vstd::prelude::*;

use super::carried::{above, carried_row, is_carried, lemma_not_above, only_carried};
use super::fields::Input;
use super::fits::own_root;
use super::laid::layout_of;
use super::meaning::fields::read_at;
use super::meaning::stages::events::{Bound, Picks};
use super::node_rows::seen_as;
use super::own_rows::{lemma_found, lemma_one_once};
use super::paired::{joined_row, joint};
use super::read_rows::{Reads, bare_row, row_is};
use super::sifted::pairs_with;
use super::unnested::column_of;
use crate::told::joined::lemma_pair_columns;
use crate::told::met::as_one;

verus! {

/// Whether a name is that of a placeholder's column.
pub(super) open spec fn of_placeholder(name: Text) -> bool {
    "$ph."@.is_prefix_of(name)
}

/// What the first of some rows has in a column in which it has a value.
pub(super) open spec fn first_there(rows: Seq<Tuple>, name: Text) -> Value
    decreases rows.len(),
{
    if rows.len() == 0 {
        Value::Missing
    } else {
        let before = first_there(rows.drop_last(), name);
        if before is Missing {
            value_at(rows.last().row, name)
        } else {
            before
        }
    }
}

/// Whether the inputs of a join are told apart by their names, which have no dot and start
/// with no `$`, as those of variables do.
pub(super) open spec fn named_apart(inputs: Seq<Input>) -> bool {
    &&& forall|i: int, j: int|
        0 <= i < inputs.len() && 0 <= j < inputs.len() && i != j ==> (#[trigger] inputs[i]).shown@
            != (#[trigger] inputs[j]).shown@
    &&& forall|i: int, k: int|
        0 <= i < inputs.len() && 0 <= k < inputs[i].shown@.len() ==> (
        #[trigger] inputs[i].shown@[k]) != '.'
    &&& forall|i: int|
        0 <= i < inputs.len() && (#[trigger] inputs[i]).shown@.len() > 0 ==> inputs[i].shown@[0]
            != '$'
}

/// Whether each row that is one of an input's has the columns of that input alone, and those
/// of placeholders.
pub(super) open spec fn rows_apart(
    inputs: Seq<Input>,
    own: spec_fn(int, Tuple, Bound) -> bool,
) -> bool {
    forall|i: int, u: Tuple, b: Bound, name: Text|
        #![trigger own(i, u, b), holds(u.row, name)]
        0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) ==> of_placeholder(name)
            || exists|of: Text| name == #[trigger] above(inputs[i], of)
}

/// Whether a row has the columns of these rows, one of each input.
pub(super) open spec fn has_all(inputs: Seq<Input>, rows: Seq<Tuple>, t: Tuple) -> bool {
    &&& t.behind == behind(rows)
    &&& forall|i: int, name: Text|
        #![trigger above(inputs[i], name), rows[i]]
        0 <= i < rows.len() ==> {
            let full = above(inputs[i], name);
            holds(t.row, full) == holds(rows[i].row, full) && value_at(t.row, full) == value_at(
                rows[i].row,
                full,
            )
        }
    &&& forall|name: Text| #[trigger]
        of_placeholder(name) ==> value_at(t.row, name) == first_there(rows, name)
}

/// Whether some rows are, one for each of the first variables, those of the events of some
/// picks.
pub(super) open spec fn rows_of_picks(
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    rows: Seq<Tuple>,
    p: Picks,
) -> bool {
    forall|i: int| 0 <= i < rows.len() ==> #[trigger] row_of_pick(vars, own, rows, p, i)
}

/// Whether a row is that of the event which some picks give the variable at its place.
pub(super) open spec fn row_of_pick(
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    rows: Seq<Tuple>,
    p: Picks,
    i: int,
) -> bool {
    p.dom().contains(vars[i]) && own(i, rows[i], p[vars[i]])
}

/// A column that a row does not have is missing.
pub(super) proof fn lemma_not_there(r: Record, name: Text)
    requires
        !holds(r, name),
    ensures
        value_at(r, name) is Missing,
{
    lemma_found(r, name);
}

/// Two inputs have no column in common.
pub(super) proof fn lemma_above_apart(inputs: Seq<Input>, i: int, j: int, n: Text, m: Text)
    requires
        named_apart(inputs),
        0 <= i < inputs.len(),
        0 <= j < inputs.len(),
        above(inputs[i], n) == above(inputs[j], m),
    ensures
        i == j,
{
    reveal_strlit(".");
    let (a, b) = (inputs[i].shown@, inputs[j].shown@);
    let (x, y) = (above(inputs[i], n), above(inputs[j], m));
    if a.len() < b.len() {
        assert(x[a.len() as int] == '.');
        assert(y[a.len() as int] == inputs[j].shown@[a.len() as int]);
    } else if b.len() < a.len() {
        assert(y[b.len() as int] == '.');
        assert(x[b.len() as int] == inputs[i].shown@[b.len() as int]);
    } else {
        assert(a =~= x.take(a.len() as int));
        assert(b =~= y.take(b.len() as int));
        if i != j {
            assert(inputs[i].shown@ != inputs[j].shown@);
        }
    }
}

/// The row of one variable more.
proof fn lemma_rows_push(
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    less: Seq<Tuple>,
    q: Picks,
    u: Tuple,
    b: Bound,
)
    requires
        less.len() < vars.len(),
        vars.no_duplicates(),
        rows_of_picks(vars, own, less, q),
        own(less.len() as int, u, b),
    ensures
        rows_of_picks(vars, own, less.push(u), q.insert(vars[less.len() as int], b)),
{
    let (rows, n) = (less.push(u), less.len() as int);
    let p = q.insert(vars[n], b);
    assert forall|i: int| 0 <= i < rows.len() implies #[trigger] row_of_pick(
        vars,
        own,
        rows,
        p,
        i,
    ) by {
        if i < n {
            assert(row_of_pick(vars, own, less, q, i));
            assert(rows[i] == less[i]);
            assert(q.dom().contains(vars[i]) && own(i, less[i], q[vars[i]]));
            assert(vars[i] != vars[n]);
            assert(p[vars[i]] == q[vars[i]]);
        } else {
            assert(rows[i] == u && p[vars[i]] == b);
        }
    }
}

/// The row of some picks has all of the rows of its variables, and no other column.
pub(super) proof fn lemma_joint_rows(
    inputs: Seq<Input>,
    vars: Seq<Text>,
    own: spec_fn(int, Tuple, Bound) -> bool,
    n: int,
    t: Tuple,
    p: Picks,
) -> (rows: Seq<Tuple>)
    requires
        1 <= n <= vars.len(),
        vars.len() == inputs.len(),
        vars.no_duplicates(),
        named_apart(inputs),
        rows_apart(inputs, own),
        joint(vars, own, n)(t, p),
    ensures
        rows.len() == n,
        rows_of_picks(vars, own, rows, p),
        has_all(inputs, rows, t),
        forall|name: Text| #[trigger]
            holds(t.row, name) ==> of_placeholder(name) || exists|i: int, of: Text|
                0 <= i < n && name == #[trigger] above(inputs[i], of),
    decreases n,
{
    if n == 1 {
        let b = choose|b: Bound| #[trigger]
            own(0, t, b) && p == Map::<Text, Bound>::empty().insert(vars[0], b);
        let rows = seq![t];
        assert(rows.drop_last() =~= Seq::empty());
        assert(rows.last() == t);
        reveal_with_fuel(behind, 2);
        assert(behind(rows) =~= t.behind);
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] row_of_pick(
            vars,
            own,
            rows,
            p,
            i,
        ) by {
            assert(i == 0 && rows[i] == t && p[vars[0]] == b);
        }
        assert(rows_of_picks(vars, own, rows, p));
        assert forall|name: Text| #[trigger] of_placeholder(name) implies value_at(t.row, name)
            == first_there(rows, name) by {
            assert(first_there(rows.drop_last(), name) is Missing);
        }
        assert forall|name: Text| #[trigger] holds(t.row, name) implies of_placeholder(name)
            || exists|i: int, of: Text| 0 <= i < n && name == #[trigger] above(inputs[i], of) by {
            if !of_placeholder(name) {
                let of = choose|of: Text| name == #[trigger] above(inputs[0], of);
                assert(name == above(inputs[0], of));
            }
        }
        rows
    } else {
        let ones = |u: Tuple, b: Bound| own(n - 1, u, b);
        let var = vars[n - 1];
        let before = joint(vars, own, n - 1);
        assert(joined_row(before, ones, var)(t, p));
        let (a, q, u, b) = choose|a: Tuple, q: Picks, u: Tuple, b: Bound|
            t == #[trigger] as_one(a, u, Clash::Left) && p == #[trigger] q.insert(var, b) && before(
                a,
                q,
            ) && ones(u, b);
        let less = lemma_joint_rows(inputs, vars, own, n - 1, a, q);
        let rows = less.push(u);
        assert(rows.drop_last() =~= less);
        assert(own(n - 1, u, b));
        assert(t.row == paired(a.row, u.row, Clash::Left));
        lemma_rows_push(vars, own, less, q, u, b);
        assert(rows_of_picks(vars, own, rows, p));
        assert forall|i: int, name: Text|
            #![trigger above(inputs[i], name), rows[i]]
            0 <= i < rows.len() implies {
            let full = above(inputs[i], name);
            holds(t.row, full) == holds(rows[i].row, full) && value_at(t.row, full) == value_at(
                rows[i].row,
                full,
            )
        } by {
            let full = above(inputs[i], name);
            lemma_pair_columns(a.row, u.row, Clash::Left, full);
            if of_placeholder(full) {
                lemma_not_above(inputs[i], name, full);
            }
            if i < n - 1 {
                assert(rows[i] == less[i]);
                if holds(u.row, full) {
                    let of = choose|of: Text| full == #[trigger] above(inputs[n - 1], of);
                    lemma_above_apart(inputs, i, n - 1, name, of);
                }
                lemma_not_there(u.row, full);
            } else {
                if holds(a.row, full) {
                    let (k, of) = choose|k: int, of: Text|
                        0 <= k < n - 1 && full == #[trigger] above(inputs[k], of);
                    lemma_above_apart(inputs, i, k, name, of);
                }
                lemma_not_there(a.row, full);
            }
        }
        assert forall|name: Text| #[trigger] of_placeholder(name) implies value_at(t.row, name)
            == first_there(rows, name) by {
            lemma_pair_columns(a.row, u.row, Clash::Left, name);
        }
        assert forall|name: Text| #[trigger] holds(t.row, name) implies of_placeholder(name)
            || exists|i: int, of: Text| 0 <= i < n && name == #[trigger] above(inputs[i], of) by {
            lemma_pair_columns(a.row, u.row, Clash::Left, name);
            if !of_placeholder(name) {
                if holds(a.row, name) {
                    let (k, of) = choose|k: int, of: Text|
                        0 <= k < n - 1 && name == #[trigger] above(inputs[k], of);
                    assert(name == above(inputs[k], of));
                } else {
                    let of = choose|of: Text| name == #[trigger] above(inputs[n - 1], of);
                    assert(name == above(inputs[n - 1], of));
                }
            }
        }
        rows
    }
}

// ---- What each of the rows is
/// A dotted name that is no placeholder's is read through no placeholder's column.
proof fn lemma_below_more(a: Record, b: Record, name: Text, most: nat)
    requires
        forall|n: Text| #[trigger]
            of_placeholder(n) || holds(a, n) == holds(b, n) && value_at(a, n) == value_at(b, n),
        !of_placeholder(name),
    ensures
        below(Value::Map(a), name, most) == below(Value::Map(b), name, most),
    decreases most,
{
    if 1 < most <= name.len() {
        let at = most - 1;
        let stem = name.take(at);
        assert(!of_placeholder(stem)) by {
            if of_placeholder(stem) {
                assert("$ph."@ =~= name.subrange(0, "$ph."@.len() as int));
            }
        }
        lemma_found(a, stem);
        lemma_found(b, stem);
        assert(holds(a, stem) == holds(b, stem) && value_at(a, stem) == value_at(b, stem));
        lemma_below_more(a, b, name, at as nat);
    }
}

/// Setting columns of placeholders changes no other.
pub(super) proof fn lemma_read_beside(row: Record, more: Record, name: Text)
    requires
        forall|k: int| 0 <= k < more.len() ==> of_placeholder((#[trigger] more[k]).0),
        !of_placeholder(name),
    ensures
        column(Value::Map(over(row, more)), name) == column(Value::Map(row), name),
{
    reveal(column);
    let is = over(row, more);
    assert forall|n: Text| #[trigger]
        of_placeholder(n) || holds(is, n) == holds(row, n) && value_at(is, n) == value_at(
            row,
            n,
        ) by {
        lemma_over(row, more, n);
        lemma_found(more, n);
        if holds(more, n) {
            assert(more[place(more, n)].0 == n);
        }
    }
    assert(of_placeholder(name) || holds(is, name) == holds(row, name));
    lemma_below_more(is, row, name, name.len());
}

/// The rows of an input for a join: each is that of an event and copy with the columns that a
/// join takes of it.
pub(super) open spec fn own_rows(reads: Seq<Reads>, names: Seq<Seq<String>>) -> spec_fn(
    int,
    Tuple,
    Bound,
) -> bool {
    |i: int, u: Tuple, b: Bound|
        exists|low: Tuple| #[trigger]
            row_is(reads[i], low, b) && u.behind == low.behind && carried_row(
                reads[i].input,
                names[i],
                low.row,
                u.row,
            ) && only_carried(reads[i].input, names[i], u.row)
}

/// They have the columns of their input alone, and those of placeholders.
pub(super) proof fn lemma_own_apart(reads: Seq<Reads>, names: Seq<Seq<String>>)
    requires
        names.len() == reads.len(),
        forall|i: int, k: int|
            0 <= i < names.len() && 0 <= k < names[i].len() ==> of_placeholder(
                (#[trigger] names[i][k])@,
            ),
    ensures
        rows_apart(reads.map_values(|r: Reads| r.input), own_rows(reads, names)),
{
    let inputs = reads.map_values(|r: Reads| r.input);
    let own = own_rows(reads, names);
    assert forall|i: int, u: Tuple, b: Bound, name: Text|
        #![trigger own(i, u, b), holds(u.row, name)]
        0 <= i < inputs.len() && own(i, u, b) && holds(u.row, name) implies of_placeholder(name)
        || exists|of: Text| name == #[trigger] above(inputs[i], of) by {
        assert(inputs[i] == reads[i].input);
        assert(only_carried(reads[i].input, names[i], u.row));
        if exists|of: Text| name == #[trigger] above(reads[i].input, of) {
            let of = choose|of: Text| name == #[trigger] above(reads[i].input, of);
            assert(name == above(inputs[i], of));
        } else {
            let k = choose|k: int| 0 <= k < names[i].len() && name == (#[trigger] names[i][k])@;
            assert(of_placeholder(names[i][k]@));
        }
    }
}

/// The value of a path that a query reads of one of its events is in the row of the join, in the
/// path's column under the variable's name: that of the event and copy which the picks give the
/// variable.
pub(super) proof fn lemma_joint_reads(
    reads: Seq<Reads>,
    names: Seq<Seq<String>>,
    rows: Seq<Tuple>,
    t: Tuple,
    b: Bound,
    i: int,
    d: int,
    k: int,
)
    requires
        has_all(reads.map_values(|r: Reads| r.input), rows, t),
        rows.len() <= reads.len(),
        0 <= i < rows.len(),
        own_rows(reads, names)(i, rows[i], b),
        forall|c: int|
            0 <= c < reads[i].bound.len() ==> of_placeholder((#[trigger] reads[i].bound[c]).0@),
        ({
            let l = layout_of(reads[i].input);
            let name = column_of(l.of, l.reads[d][k]);
            &&& 0 <= d < l.reads.len()
            &&& 0 <= k < l.reads[d].len()
            &&& !l.reads[d][k].list
            &&& is_carried(reads[i].input, name)
            &&& !of_placeholder(name)
        }),
    ensures
        ({
            let l = layout_of(reads[i].input);
            one(column(Value::Map(t.row), above(reads[i].input, column_of(l.of, l.reads[d][k]))))
                == one(
                read_at(
                    reads[i].q,
                    seen_as(reads[i].came, reads[i].events[b.row as int].row, b.copy),
                    own_root(reads[i].input.source),
                    l.reads[d][k].under,
                ),
            )
        }),
{
    let r = reads[i];
    let l = layout_of(r.input);
    let name = column_of(l.of, l.reads[d][k]);
    let full = above(r.input, name);
    let inputs = reads.map_values(|r: Reads| r.input);
    assert(inputs[i] == r.input);
    assert(above(inputs[i], name) == full);
    let low = choose|low: Tuple| #[trigger]
        row_is(r, low, b) && rows[i].behind == low.behind && carried_row(
            r.input,
            names[i],
            low.row,
            rows[i].row,
        ) && only_carried(r.input, names[i], rows[i].row);
    assert(holds(rows[i].row, full) && value_at(rows[i].row, full) == one(
        column(Value::Map(low.row), name),
    ));
    reveal(column);
    assert(column(Value::Map(t.row), full) == value_at(t.row, full));
    lemma_one_once(column(Value::Map(low.row), name));
    let bare = choose|bare: Tuple| #[trigger]
        bare_row(r, bare, b) && low == (Tuple {
            row: over(bare.row, pairs_with(r.bound, (r.values)(b))),
            ..bare
        });
    let more = pairs_with(r.bound, (r.values)(b));
    assert forall|c: int| 0 <= c < more.len() implies of_placeholder((#[trigger] more[c]).0) by {
        assert(more[c].0 == r.bound[c].0@);
    }
    lemma_read_beside(bare.row, more, name);
    assert(!l.reads[d][k].list);
}

} // verus!
