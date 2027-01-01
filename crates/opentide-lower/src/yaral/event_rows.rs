//! The rows that one event gives where repeated fields are unnested: one for each copy of
//! it, with the value of each path in that copy.
//!
//! What is proved (`lemma_event_rows`): columns set level by level, each level's lists
//! opened behind them, give as many rows as there are copies, and the row at each place
//! has, of the copy at that place, what each path has there (`stands`).
//!
//! Ghost only: `fields::Input::plan` makes the nodes, `node_rows` reads them.

use opentide_semantics::env::{Table, Tuple};
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::value::{Record, Text, Value, column, holds, one, over, value_at};
use opentide_semantics::words::{DropKeep, Maps};
use vstd::prelude::*;

use super::meaning::asked::{Asked, Step, Typing};

use super::meaning::stages::copies::Copy;
use super::opened::{
    agree, closed, each_of, found, is_list, items, key, last_open, lemma_agree, lemma_each_itself,
    lemma_each_push, lemma_found, lemma_insert_agrees, lemma_key_unique, lemma_last_open,
    lemma_prefix, open_one, opened, opener,
};
use super::own::{names_only, repeated_at};
use super::own_rows::lemma_found as lemma_place_found;
use super::spelled::unique::{reader_steps, spelled};
use super::unnested::{
    Reading, bare, column_of, depth_of, element_of, filling, has_only, lemma_column_unique,
    lemma_depth, lemma_element_apart, lemma_element_unique, lemma_elements_held, lemma_first,
    lemma_read_below, level_of, readable, shaped_in, source_of, stem_of, wanted,
};
use crate::told::expanded::{
    Opening, count, element_at, elements as spread_of, lists_of, row_at, rows_of, stays,
};

verus! {

/// What an input sets and unnests at each level.
pub(super) ghost struct Layout {
    /// The message that its paths start in.
    pub of: Typing,
    /// The paths whose columns are set at each level.
    pub reads: Seq<Seq<Reading>>,
    /// The repeated fields that are unnested behind them.
    pub lists: Seq<Seq<Seq<Step>>>,
}

/// Whether each path is at its level, and what it is read from is unnested at the one
/// before; and each repeated field's list is set where it is unnested, once.
pub(super) open spec fn laid(l: Layout) -> bool {
    &&& l.reads.len() == l.lists.len()
    &&& forall|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() ==> reads_well(
            l,
            d,
            #[trigger] l.reads[d][i],
        )
    &&& forall|d: int, k: int|
        0 <= d < l.lists.len() && 0 <= k < l.lists[d].len() ==> opens_well(
            l,
            d,
            #[trigger] l.lists[d][k],
        )
    &&& forall|d: int| 0 <= d < l.lists.len() ==> (#[trigger] l.lists[d]).no_duplicates()
}

/// Whether a path is one that is set at a level.
pub(super) open spec fn reads_well(l: Layout, d: int, r: Reading) -> bool {
    &&& readable(l.of, r)
    &&& level_of(l.of, r) == d
    &&& stem_of(l.of, r) > 0 ==> d > 0 && l.lists[d - 1].contains(r.under.take(stem_of(l.of, r)))
}

/// Whether a repeated field is one that is unnested at a level.
pub(super) open spec fn opens_well(l: Layout, d: int, list: Seq<Step>) -> bool {
    &&& is_list(l.of, list)
    &&& reader_steps(list)
    &&& l.reads[d].contains(whole_of(list))
}

/// A repeated field with its whole list.
pub(super) open spec fn whole_of(list: Seq<Step>) -> Reading {
    Reading { under: list, list: true }
}

/// Whether what an event has at each of the paths is of the shape that the schema gives.
pub(super) open spec fn event_shaped(l: Layout, e: Record) -> bool {
    forall|d: int, i: int|
        0 <= d < l.reads.len() && 0 <= i < l.reads[d].len() ==> shaped_in(
            l.of,
            Value::Map(e),
            #[trigger] l.reads[d][i],
        )
}

/// Whether an event has no column with the name of an element: "a field whose own name
/// starts with `$` is written with two".
pub(super) open spec fn has_no_element(e: Record) -> bool {
    has_only(e, |name: Text| false)
}

/// How many repeated fields are unnested at the level before `ns`.
pub(super) open spec fn many(l: Layout, ns: int) -> int {
    if ns <= 0 {
        0
    } else {
        l.lists[ns - 1].len() as int
    }
}

/// Whether the `i`-th field of level `d` is unnested, where `ns` levels are set and `k`
/// fields of the last one unnested.
pub(super) open spec fn is_open(l: Layout, ns: int, k: int, d: int, i: int) -> bool {
    0 <= d < ns && 0 <= i < l.lists[d].len() && (d == ns - 1 ==> i < k)
}

/// Whether a column is set or made by then.
pub(super) open spec fn made(l: Layout, name: Text, ns: int, k: int) -> bool {
    ||| exists|d: int, i: int|
        0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
            == name
    ||| exists|d: int, i: int|
        is_open(l, ns, k, d, i) && element_of(#[trigger] l.lists[d][i]) == name
}

/// Whether a repeated field is unnested by then.
pub(super) open spec fn opened_by(l: Layout, names: Seq<Text>, ns: int, k: int) -> bool {
    exists|d: int, i: int| is_open(l, ns, k, d, i) && key(#[trigger] l.lists[d][i]) == names
}

/// Whether a row has a value in a column.
pub(super) open spec fn has_value(row: Record, name: Text, v: Value) -> bool {
    holds(row, name) && value_at(row, name) == v
}

/// Whether a row is that of a copy of an event: with what each path that is set has in the
/// copy, each element that is still to be read, the events behind, and in every other
/// column what the event had.
pub(super) open spec fn stands(
    q: Asked,
    l: Layout,
    e: Tuple,
    c: Copy,
    t: Tuple,
    ns: int,
    k: int,
) -> bool {
    &&& t.behind == e.behind
    &&& forall|d: int, i: int|
        0 <= d < ns && 0 <= i < l.reads[d].len() ==> has_value(
            t.row,
            column_of(l.of, #[trigger] l.reads[d][i]),
            wanted(q, c, l.of, Value::Map(e.row), l.reads[d][i]),
        )
    &&& ns > 0 ==> forall|i: int|
        0 <= i < k ==> has_value(
            t.row,
            element_of(#[trigger] l.lists[ns - 1][i]),
            found(c, l.of, Value::Map(e.row), l.lists[ns - 1][i]),
        )
    &&& forall|name: Text| #[trigger]
        holds(t.row, name) != holds(e.row, name) || value_at(t.row, name) != value_at(e.row, name)
            ==> made(l, name, ns, k)
    &&& forall|names: Seq<Text>| #[trigger] c.dom().contains(names) ==> opened_by(l, names, ns, k)
}

/// The level of a repeated field is how many are above it.
proof fn lemma_list_level(l: Layout, d: int, k: int)
    requires
        laid(l),
        0 <= d < l.lists.len(),
        0 <= k < l.lists[d].len(),
    ensures
        opens_well(l, d, l.lists[d][k]),
        reads_well(l, d, whole_of(l.lists[d][k])),
        depth_of(l.of, l.lists[d][k], l.lists[d][k].len() - 1) == d,
        depth_of(l.of, l.lists[d][k], l.lists[d][k].len() as int) == d + 1,
{
    let list = l.lists[d][k];
    assert(opens_well(l, d, list));
    let i = choose|i: int| 0 <= i < l.reads[d].len() && l.reads[d][i] == whole_of(list);
    assert(reads_well(l, d, l.reads[d][i]));
}

/// A column that is made by then has the name of an element only where it is one of a
/// field of a level before.
#[verifier::spinoff_prover]
proof fn lemma_made_element(l: Layout, list: Seq<Step>, ns: int, k: int)
    requires
        laid(l),
        0 <= ns <= l.reads.len(),
        is_list(l.of, list),
        reader_steps(list),
        made(l, element_of(list), ns, k),
    ensures
        depth_of(l.of, list, list.len() - 1) < ns,
        depth_of(l.of, list, list.len() as int) <= ns,
        depth_of(l.of, list, list.len() as int) < ns || exists|d: int, i: int|
            is_open(l, ns, k, d, i) && #[trigger] l.lists[d][i] == list,
{
    let name = element_of(list);
    if exists|d: int, i: int|
        0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
            == name {
        let (d, i) = choose|d: int, i: int|
            0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
                == name;
        assert(reads_well(l, d, l.reads[d][i]));
        lemma_element_apart(l.of, list, l.reads[d][i]);
        lemma_depth(l.of, list, list.len() - 1, list.len() as int);
    } else {
        let (d, i) = choose|d: int, i: int|
            is_open(l, ns, k, d, i) && element_of(#[trigger] l.lists[d][i]) == name;
        lemma_list_level(l, d, i);
        lemma_element_unique(l.of, l.lists[d][i], list);
    }
}

/// What a path is read from has, in the row of a copy, what the path has in the copy.
#[verifier::spinoff_prover]
proof fn lemma_cell(q: Asked, l: Layout, e: Tuple, c: Copy, t: Tuple, ns: int, r: Reading)
    requires
        laid(l),
        0 <= ns < l.reads.len(),
        reads_well(l, ns, r),
        shaped_in(l.of, Value::Map(e.row), r),
        has_no_element(e.row),
        stands(q, l, e, c, t, ns, many(l, ns)),
        ns == 0 ==> t.row == e.row,
    ensures
        one(column(Value::Map(t.row), source_of(l.of, r))) == one(
            bare(c, l.of, Value::Map(e.row), r),
        ),
{
    let v = Value::Map(e.row);
    let under = r.under;
    let n = under.len() as int;
    let to = if r.list {
        n - 1
    } else {
        n
    };
    let p = last_open(l.of, under, to);
    let k = many(l, ns);
    lemma_last_open(l.of, under, to);
    lemma_depth(l.of, under, to, n);
    lemma_depth(l.of, under, p, to);
    lemma_depth(l.of, under, 0, to);
    assert(p == stem_of(l.of, r));
    if !r.list {
        lemma_found(c, l.of, v, under);
    }
    if p == 0 {
        assert(ns == 0);
        assert(under.subrange(0, n) =~= under);
        if !r.list {
            assert(!repeated_at(l.of, under, n - 1));
        }
        assert(last_open(l.of, under, n - 1) == 0);
        super::unnested::lemma_text_there(under);
        assert(bare(c, l.of, v, r) == column(v, spelled(under)));
    } else {
        let up = under.take(p);
        assert(l.lists[ns - 1].contains(up));
        let above = l.lists[ns - 1];
        let i = choose|i: int| 0 <= i < above.len() && above[i] == up;
        assert(has_value(t.row, element_of(l.lists[ns - 1][i]), found(c, l.of, v, up)));
        if p == n {
            assert(up =~= under);
            super::own_rows::lemma_whole_column(t.row, element_of(under));
        } else {
            let some = |name: Text| made(l, name, ns, k);
            assert(has_only(t.row, some)) by {
                assert forall|name: Text| #[trigger]
                    holds(t.row, name) && name.len() > 9 && name.take(9)
                        == "$element."@ implies some(name) by {
                    if !made(l, name, ns, k) {
                        assert(holds(e.row, name));
                    }
                }
            }
            assert forall|m: int| p < m <= n implies !some(
                #[trigger] element_of(under.take(m)),
            ) by {
                let down = under.take(m);
                if made(l, element_of(down), ns, k) {
                    lemma_element_made_repeated(l, under, m, ns, k);
                    lemma_prefix(l.of, under, m);
                    assert(repeated_at(l.of, under, m - 1));
                    assert(m == n && r.list);
                    assert(down =~= under);
                    lemma_made_element(l, under, ns, k);
                }
            }
            lemma_read_below(l.of, t.row, under, p, some);
            super::unnested::lemma_rest_there(under, p);
            assert(last_open(l.of, under, n - 1) == p) by {
                if !r.list {
                    assert(!repeated_at(l.of, under, n - 1));
                }
            }
        }
    }
}

/// A path's first steps that an element's column is made for are a repeated field.
proof fn lemma_element_made_repeated(l: Layout, under: Seq<Step>, m: int, ns: int, k: int)
    requires
        laid(l),
        0 <= ns <= l.reads.len(),
        0 < m <= under.len(),
        names_only(under),
        reader_steps(under),
        made(l, element_of(under.take(m)), ns, k),
    ensures
        is_list(l.of, under.take(m)),
        reader_steps(under.take(m)),
{
    let list = under.take(m);
    let name = element_of(list);
    lemma_first(under, m);
    if exists|d: int, i: int|
        0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
            == name {
        let (d, i) = choose|d: int, i: int|
            0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
                == name;
        assert(reads_well(l, d, l.reads[d][i]));
        super::unnested::lemma_element_text(l.of, l.reads[d][i], list);
    } else {
        let (d, i) = choose|d: int, i: int|
            is_open(l, ns, k, d, i) && element_of(#[trigger] l.lists[d][i]) == name;
        lemma_list_level(l, d, i);
        super::unnested::lemma_element_text(
            l.of,
            Reading { under: l.lists[d][i], list: false },
            list,
        );
    }
}

/// The columns that a level sets in a row.
pub(super) open spec fn set_of(q: Asked, l: Layout, d: int, row: Record) -> Record {
    Seq::new(
        l.reads[d].len(),
        |i: int|
            (
                column_of(l.of, l.reads[d][i]),
                filling(
                    q,
                    l.of,
                    l.reads[d][i],
                    one(column(Value::Map(row), source_of(l.of, l.reads[d][i]))),
                ),
            ),
    )
}

/// A row with a level's columns set.
pub(super) open spec fn set_row(q: Asked, l: Layout, d: int, t: Tuple) -> Tuple {
    Tuple { row: over(t.row, set_of(q, l, d, t.row)), ..t }
}

/// A level's columns are set in the row of a copy as the copy has them.
#[verifier::spinoff_prover]
proof fn lemma_set_step(q: Asked, l: Layout, e: Tuple, c: Copy, t: Tuple, ns: int)
    requires
        laid(l),
        0 <= ns < l.reads.len(),
        event_shaped(l, e.row),
        has_no_element(e.row),
        stands(q, l, e, c, t, ns, many(l, ns)),
        ns == 0 ==> t.row == e.row,
    ensures
        stands(q, l, e, c, set_row(q, l, ns, t), ns + 1, 0),
{
    let v = Value::Map(e.row);
    let more = set_of(q, l, ns, t.row);
    let row = set_row(q, l, ns, t).row;
    let k = many(l, ns);
    assert forall|i: int| 0 <= i < l.reads[ns].len() implies #[trigger] more[i] == (
        column_of(l.of, l.reads[ns][i]),
        wanted(q, c, l.of, v, l.reads[ns][i]),
    ) by {
        assert(reads_well(l, ns, l.reads[ns][i]));
        assert(shaped_in(l.of, v, l.reads[ns][i]));
        lemma_cell(q, l, e, c, t, ns, l.reads[ns][i]);
    }
    assert forall|d: int, i: int| 0 <= d < ns + 1 && 0 <= i < l.reads[d].len() implies has_value(
        row,
        column_of(l.of, #[trigger] l.reads[d][i]),
        wanted(q, c, l.of, v, l.reads[d][i]),
    ) by {
        let r = l.reads[d][i];
        let name = column_of(l.of, r);
        assert(reads_well(l, d, r));
        lemma_over(t.row, more, name);
        lemma_place_found(more, name);
        let at = opentide_semantics::value::place(more, name);
        if at >= 0 {
            assert(reads_well(l, ns, l.reads[ns][at]));
            assert(more[at].0 == column_of(l.of, l.reads[ns][at]));
            lemma_column_unique(l.of, r, l.reads[ns][at]);
        } else {
            if d == ns {
                assert(more[i].0 == name);
            }
        }
    }
    assert forall|name: Text| #[trigger]
        holds(row, name) != holds(e.row, name) || value_at(row, name) != value_at(
            e.row,
            name,
        ) implies made(l, name, ns + 1, 0) by {
        lemma_over(t.row, more, name);
        lemma_place_found(more, name);
        let at = opentide_semantics::value::place(more, name);
        if at >= 0 {
            assert(column_of(l.of, l.reads[ns][at]) == name);
        } else {
            assert(holds(t.row, name) != holds(e.row, name) || value_at(t.row, name) != value_at(
                e.row,
                name,
            ));
            lemma_made_more(l, name, ns, k, ns + 1, 0);
        }
    }
    assert forall|names: Seq<Text>| #[trigger] c.dom().contains(names) implies opened_by(
        l,
        names,
        ns + 1,
        0,
    ) by {
        lemma_opened_more(l, names, ns, k, ns + 1, 0);
    }
}

/// Whether what is made by then is made by a later point too.
spec fn later(l: Layout, ns: int, k: int, ms: int, j: int) -> bool {
    (ms == ns && k <= j) || (ms == ns + 1 && k == many(l, ns))
}

proof fn lemma_made_more(l: Layout, name: Text, ns: int, k: int, ms: int, j: int)
    requires
        made(l, name, ns, k),
        later(l, ns, k, ms, j),
    ensures
        made(l, name, ms, j),
{
    if exists|d: int, i: int|
        0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
            == name {
        let (d, i) = choose|d: int, i: int|
            0 <= d < ns && 0 <= i < l.reads[d].len() && column_of(l.of, #[trigger] l.reads[d][i])
                == name;
        assert(column_of(l.of, l.reads[d][i]) == name);
    } else {
        let (d, i) = choose|d: int, i: int|
            is_open(l, ns, k, d, i) && element_of(#[trigger] l.lists[d][i]) == name;
        assert(is_open(l, ms, j, d, i) && element_of(l.lists[d][i]) == name);
    }
}

proof fn lemma_opened_more(l: Layout, names: Seq<Text>, ns: int, k: int, ms: int, j: int)
    requires
        opened_by(l, names, ns, k),
        later(l, ns, k, ms, j),
    ensures
        opened_by(l, names, ms, j),
{
    let (d, i) = choose|d: int, i: int|
        is_open(l, ns, k, d, i) && key(#[trigger] l.lists[d][i]) == names;
    assert(is_open(l, ms, j, d, i) && key(l.lists[d][i]) == names);
}

/// What a node that unnests a repeated field is told.
pub(super) open spec fn opening_of(of: Typing, list: Seq<Step>) -> Opening {
    Opening {
        columns: seq![(column_of(of, whole_of(list)), element_of(list))],
        index: None,
        missing: DropKeep::Keep,
        empty: DropKeep::Keep,
        maps: Maps::One,
        most: None,
    }
}

/// How many rows a row gives, and what each has.
proof fn lemma_opens_row(of: Typing, list: Seq<Step>, t: Tuple)
    requires
        holds(t.row, column_of(of, whole_of(list))),
    ensures
        ({
            let o = opening_of(of, list);
            let all = spread_of(value_at(t.row, column_of(of, whole_of(list))), Maps::One);
            &&& rows_of(t, o).len() == if all.len() == 0 {
                1
            } else {
                all.len()
            }
            &&& forall|i: int, name: Text|
                #![trigger value_at(rows_of(t, o)[i].row, name)]
                #![trigger holds(rows_of(t, o)[i].row, name)]
                0 <= i < rows_of(t, o).len() ==> holds(rows_of(t, o)[i].row, name) == (name
                    == element_of(list) || holds(t.row, name)) && value_at(
                    rows_of(t, o)[i].row,
                    name,
                ) == if name == element_of(list) {
                    element_at(all, i)
                } else {
                    value_at(t.row, name)
                }
            &&& forall|i: int|
                0 <= i < rows_of(t, o).len() ==> (#[trigger] rows_of(t, o)[i]).behind == t.behind
        }),
{
    let o = opening_of(of, list);
    let from = column_of(of, whole_of(list));
    let all = spread_of(value_at(t.row, from), Maps::One);
    super::own_rows::lemma_whole_column(t.row, from);
    assert(o.columns[0].0 == from);
    assert(lists_of(t, o) =~= seq![all]);
    reveal_with_fuel(opentide_semantics::nodes::longest, 2);
    assert(seq![all].drop_last() =~= Seq::<Seq<Value>>::empty());
    assert(stays(t, o));
    assert(count(t, o) == if all.len() == 0 {
        1
    } else {
        all.len()
    });
    assert forall|i: int, name: Text|
        #![trigger value_at(rows_of(t, o)[i].row, name)]
        #![trigger holds(rows_of(t, o)[i].row, name)]
        0 <= i < rows_of(t, o).len() implies holds(rows_of(t, o)[i].row, name) == (name
        == element_of(list) || holds(t.row, name)) && value_at(rows_of(t, o)[i].row, name)
        == if name == element_of(list) {
        element_at(all, i)
    } else {
        value_at(t.row, name)
    } by {
        let more = crate::told::expanded::set_at(t, o, i);
        assert(more.len() == 1);
        assert(more[0] == (element_of(list), element_at(all, i)));
        assert(rows_of(t, o)[i] == row_at(t, o, i));
        lemma_over(t.row, more, name);
        lemma_place_found(more, name);
    }
}

/// Unnesting a repeated field in the row of a copy gives the rows of the copies that
/// opening the field makes of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_open_step(q: Asked, l: Layout, e: Tuple, c: Copy, t: Tuple, ns: int, k: int)
    requires
        laid(l),
        0 < ns <= l.reads.len(),
        0 <= k < l.lists[ns - 1].len(),
        event_shaped(l, e.row),
        stands(q, l, e, c, t, ns, k),
    ensures
        ({
            let list = l.lists[ns - 1][k];
            let rows = rows_of(t, opening_of(l.of, list));
            let cs = open_one(c, l.of, Value::Map(e.row), list);
            &&& rows.len() == cs.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> stands(
                    q,
                    l,
                    e,
                    #[trigger] cs[i],
                    #[trigger] rows[i],
                    ns,
                    k + 1,
                )
        }),
{
    let v = Value::Map(e.row);
    let list = l.lists[ns - 1][k];
    let rows = rows_of(t, opening_of(l.of, list));
    let cs = open_one(c, l.of, v, list);
    let all = items(c, l.of, v, list);
    let w = whole_of(list);
    lemma_list_level(l, ns - 1, k);
    let set = l.reads[ns - 1];
    let at = choose|at: int| 0 <= at < set.len() && set[at] == w;
    assert(shaped_in(l.of, v, l.reads[ns - 1][at]));
    assert(has_value(t.row, column_of(l.of, l.reads[ns - 1][at]), wanted(q, c, l.of, v, w)));
    lemma_elements_held(q, c, l.of, v, w);
    lemma_opens_row(l.of, list, t);
    assert(!c.dom().contains(key(list))) by {
        if c.dom().contains(key(list)) {
            assert(opened_by(l, key(list), ns, k));
            let (d, i) = choose|d: int, i: int|
                is_open(l, ns, k, d, i) && key(#[trigger] l.lists[d][i]) == key(list);
            lemma_list_level(l, d, i);
            lemma_key_unique(l.lists[d][i], list);
            assert(l.lists[ns - 1].no_duplicates());
        }
    }
    assert forall|i: int| 0 <= i < rows.len() implies stands(
        q,
        l,
        e,
        #[trigger] cs[i],
        #[trigger] rows[i],
        ns,
        k + 1,
    ) by {
        let (a, row) = (cs[i], rows[i].row);
        if all.len() > 0 {
            assert(a == c.insert(key(list), i as nat));
            lemma_insert_agrees(c, i as nat, l.of, list);
            lemma_agree(a, c, l.of, v, list);
        }
        lemma_found(a, l.of, v, list);
        assert(element_at(all, i) == found(a, l.of, v, list)) by {
            if all.len() > 0 {
                assert(!(all[i] is List));
            }
        }
        assert forall|d: int, j: int| 0 <= d < ns && 0 <= j < l.reads[d].len() implies has_value(
            row,
            column_of(l.of, #[trigger] l.reads[d][j]),
            wanted(q, a, l.of, v, l.reads[d][j]),
        ) by {
            let r = l.reads[d][j];
            assert(reads_well(l, d, r));
            assert(has_value(t.row, column_of(l.of, r), wanted(q, c, l.of, v, r)));
            if column_of(l.of, r) == element_of(list) {
                lemma_element_apart(l.of, list, r);
            }
            lemma_bare_same(l, a, c, v, r, list, ns);
        }
        assert forall|j: int| 0 <= j < k + 1 implies has_value(
            row,
            element_of(#[trigger] l.lists[ns - 1][j]),
            found(a, l.of, v, l.lists[ns - 1][j]),
        ) by {
            if j < k {
                let other = l.lists[ns - 1][j];
                assert(has_value(t.row, element_of(other), found(c, l.of, v, other)));
                lemma_list_level(l, ns - 1, j);
                assert(other != list) by {
                    assert(l.lists[ns - 1].no_duplicates());
                }
                if element_of(other) == element_of(list) {
                    lemma_element_unique(l.of, other, list);
                }
                lemma_agrees_beside(l, a, c, other, list, ns, other.len() as int);
                lemma_agrees_beside(l, a, c, other, list, ns, other.len() - 1);
                lemma_agree(a, c, l.of, v, other);
            }
        }
        assert forall|name: Text| #[trigger]
            holds(row, name) != holds(e.row, name) || value_at(row, name) != value_at(
                e.row,
                name,
            ) implies made(l, name, ns, k + 1) by {
            if name == element_of(list) {
                assert(is_open(l, ns, k + 1, ns - 1, k));
                assert(element_of(l.lists[ns - 1][k]) == name);
            } else {
                assert(holds(t.row, name) != holds(e.row, name) || value_at(t.row, name)
                    != value_at(e.row, name));
                lemma_made_more(l, name, ns, k, ns, k + 1);
            }
        }
        assert forall|names: Seq<Text>| #[trigger] a.dom().contains(names) implies opened_by(
            l,
            names,
            ns,
            k + 1,
        ) by {
            if names == key(list) {
                assert(is_open(l, ns, k + 1, ns - 1, k));
                assert(key(l.lists[ns - 1][k]) == names);
            } else {
                assert(c.dom().contains(names));
                lemma_opened_more(l, names, ns, k, ns, k + 1);
            }
        }
    }
}

/// Whether two copies differ in one repeated field alone.
spec fn beside(a: Copy, c: Copy, list: Seq<Step>) -> bool {
    forall|names: Seq<Text>|
        names != key(list) ==> #[trigger] a.dom().contains(names) == c.dom().contains(names) && (
        a.dom().contains(names) ==> a[names] == c[names])
}

/// Copies that differ in a field agree on a path that does not go through it, as one with
/// too few repeated fields does not.
proof fn lemma_agrees_beside(
    l: Layout,
    a: Copy,
    c: Copy,
    under: Seq<Step>,
    list: Seq<Step>,
    ns: int,
    n: int,
)
    requires
        beside(a, c, list),
        0 <= n <= under.len(),
        names_only(under),
        names_only(list),
        depth_of(l.of, list, list.len() as int) == ns,
        list.len() > 0,
        depth_of(l.of, under, n) < ns || (under != list && n == under.len() && depth_of(
            l.of,
            under,
            n,
        ) == ns && repeated_at(l.of, under, n - 1)),
    ensures
        agree(a, c, l.of, under, n),
{
    assert forall|k: int| 0 <= k < n && #[trigger] repeated_at(l.of, under, k) implies (
    a.dom().contains(key(under.take(k + 1))) == c.dom().contains(key(under.take(k + 1)))) && (
    a.dom().contains(key(under.take(k + 1))) ==> a[key(under.take(k + 1))] == c[key(
        under.take(k + 1),
    )]) by {
        let up = under.take(k + 1);
        lemma_prefix(l.of, under, k + 1);
        if key(up) == key(list) {
            lemma_key_unique(up, list);
            lemma_depth(l.of, under, k + 1, k + 1);
            lemma_depth(l.of, under, k + 1, n);
            if k + 1 == under.len() {
                assert(up =~= under);
            } else {
                lemma_depth(l.of, under, k + 1, under.len() - 1);
                lemma_depth(l.of, under, under.len() - 1, under.len() as int);
            }
        }
        assert(a.dom().contains(key(up)) == c.dom().contains(key(up)));
    }
}

/// What a path of a level before has in a copy stays where one more field is unnested.
proof fn lemma_bare_same(
    l: Layout,
    a: Copy,
    c: Copy,
    v: Value,
    r: Reading,
    list: Seq<Step>,
    ns: int,
)
    requires
        beside(a, c, list),
        readable(l.of, r),
        level_of(l.of, r) < ns,
        is_list(l.of, list),
        depth_of(l.of, list, list.len() as int) == ns,
    ensures
        bare(a, l.of, v, r) == bare(c, l.of, v, r),
{
    let n = r.under.len() as int;
    lemma_depth(l.of, r.under, n - 1, n);
    lemma_agrees_beside(l, a, c, r.under, list, ns, n - 1);
    if !r.list {
        lemma_agrees_beside(l, a, c, r.under, list, ns, n);
    }
    lemma_agree(a, c, l.of, v, r.under);
}

/// What is done of a row where a level's columns are set.
pub(super) open spec fn setter(q: Asked, l: Layout, d: int) -> spec_fn(Tuple) -> Table {
    |t: Tuple| seq![set_row(q, l, d, t)]
}

/// What is done of a row where a repeated field is unnested.
pub(super) open spec fn spreader(of: Typing, list: Seq<Step>) -> spec_fn(Tuple) -> Table {
    |t: Tuple| rows_of(t, opening_of(of, list))
}

/// The rows that some rows give, where `ns` levels are set and `k` fields of the last one
/// unnested.
pub(super) open spec fn rows_at(q: Asked, l: Layout, ts: Table, ns: int, k: int) -> Table
    decreases ns, k,
{
    if ns <= 0 {
        ts
    } else if k <= 0 {
        each_of(rows_at(q, l, ts, ns - 1, many(l, ns - 1)), setter(q, l, ns - 1))
    } else {
        each_of(rows_at(q, l, ts, ns, k - 1), spreader(l.of, l.lists[ns - 1][k - 1]))
    }
}

/// The repeated fields that are unnested by then, in the order they are.
pub(super) open spec fn lists_at(l: Layout, ns: int, k: int) -> Seq<Seq<Step>>
    decreases ns, k,
{
    if ns <= 0 {
        Seq::empty()
    } else if k <= 0 {
        lists_at(l, ns - 1, many(l, ns - 1))
    } else {
        lists_at(l, ns, k - 1).push(l.lists[ns - 1][k - 1])
    }
}

/// Two rows of things that give as many of each pair give pairs.
pub(super) proof fn lemma_each_pair<A, B, C, D>(
    xs: Seq<A>,
    ys: Seq<B>,
    f: spec_fn(A) -> Seq<C>,
    g: spec_fn(B) -> Seq<D>,
    good: spec_fn(C, D) -> bool,
)
    requires
        xs.len() == ys.len(),
        forall|i: int|
            0 <= i < xs.len() ==> f(#[trigger] xs[i]).len() == g(ys[i]).len() && forall|j: int|
                0 <= j < f(xs[i]).len() ==> good(#[trigger] f(xs[i])[j], g(ys[i])[j]),
    ensures
        each_of(xs, f).len() == each_of(ys, g).len(),
        forall|n: int|
            0 <= n < each_of(xs, f).len() ==> good(#[trigger] each_of(xs, f)[n], each_of(ys, g)[n]),
    decreases xs.len(),
{
    if xs.len() == 0 {
        assert(xs.map_values(f) =~= Seq::<Seq<C>>::empty());
        assert(ys.map_values(g) =~= Seq::<Seq<D>>::empty());
        assert(Seq::<Seq<C>>::empty().flatten() =~= Seq::<C>::empty());
        assert(Seq::<Seq<D>>::empty().flatten() =~= Seq::<D>::empty());
    } else {
        let (a, b) = (xs.drop_last(), ys.drop_last());
        assert(a.push(xs.last()) =~= xs);
        assert(b.push(ys.last()) =~= ys);
        assert forall|i: int| 0 <= i < a.len() implies f(#[trigger] a[i]).len() == g(b[i]).len()
            && forall|j: int|
            0 <= j < f(a[i]).len() ==> good(#[trigger] f(a[i])[j], g(b[i])[j]) by {
            assert(a[i] == xs[i] && b[i] == ys[i]);
        }
        lemma_each_pair(a, b, f, g, good);
        lemma_each_push(a, xs.last(), f);
        lemma_each_push(b, ys.last(), g);
        let n = xs.len() - 1;
        assert(f(xs[n]).len() == g(ys[n]).len());
    }
}

/// The rows of one event are those of its copies, one for each, in the order in which the
/// fields are unnested.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_event_rows(q: Asked, l: Layout, e: Tuple, ns: int, k: int)
    requires
        laid(l),
        0 <= ns <= l.reads.len(),
        0 <= k <= many(l, ns),
        event_shaped(l, e.row),
        has_no_element(e.row),
    ensures
        ({
            let rows = rows_at(q, l, seq![e], ns, k);
            let cs = opened(seq![Map::empty()], l.of, Value::Map(e.row), lists_at(l, ns, k));
            &&& rows.len() == cs.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> stands(q, l, e, cs[i], #[trigger] rows[i], ns, k)
            &&& ns == 0 ==> rows == seq![e]
        }),
    decreases ns, k,
{
    let v = Value::Map(e.row);
    let none: Copy = Map::empty();
    let good = |t: Tuple, c: Copy| stands(q, l, e, c, t, ns, k);
    if ns <= 0 {
        assert(stands(q, l, e, none, e, 0, 0));
    } else if k <= 0 {
        let m = ns - 1;
        lemma_event_rows(q, l, e, m, many(l, m));
        let xs = rows_at(q, l, seq![e], m, many(l, m));
        let cs = opened(seq![none], l.of, v, lists_at(l, m, many(l, m)));
        let f = setter(q, l, m);
        let g = |c: Copy| seq![c];
        lemma_each_itself(cs, g);
        assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]).len() == g(cs[i]).len()
            && forall|j: int|
            0 <= j < f(xs[i]).len() ==> good(#[trigger] f(xs[i])[j], g(cs[i])[j]) by {
            assert(stands(q, l, e, cs[i], xs[i], m, many(l, m)));
            lemma_set_step(q, l, e, cs[i], xs[i], m);
        }
        lemma_each_pair(xs, cs, f, g, good);
    } else {
        lemma_event_rows(q, l, e, ns, k - 1);
        let list = l.lists[ns - 1][k - 1];
        let xs = rows_at(q, l, seq![e], ns, k - 1);
        let before = lists_at(l, ns, k - 1);
        let cs = opened(seq![none], l.of, v, before);
        let f = spreader(l.of, list);
        let g = opener(l.of, v, list);
        assert(before.push(list).drop_last() =~= before);
        assert(before.push(list).last() == list);
        assert forall|i: int| 0 <= i < xs.len() implies f(#[trigger] xs[i]).len() == g(cs[i]).len()
            && forall|j: int|
            0 <= j < f(xs[i]).len() ==> good(#[trigger] f(xs[i])[j], g(cs[i])[j]) by {
            assert(stands(q, l, e, cs[i], xs[i], ns, k - 1));
            lemma_open_step(q, l, e, cs[i], xs[i], ns, k - 1);
        }
        lemma_each_pair(xs, cs, f, g, good);
    }
}

/// A repeated field of a level before is unnested by then.
pub(super) proof fn lemma_among(l: Layout, ns: int, k: int, d: int, i: int)
    requires
        0 <= ns <= l.lists.len(),
        0 <= k <= many(l, ns),
        is_open(l, ns, k, d, i),
    ensures
        lists_at(l, ns, k).contains(l.lists[d][i]),
    decreases ns, k,
{
    let all = lists_at(l, ns, k);
    if k <= 0 {
        lemma_among(l, ns - 1, many(l, ns - 1), d, i);
    } else {
        let before = lists_at(l, ns, k - 1);
        if d == ns - 1 && i == k - 1 {
            assert(all[before.len() as int] == l.lists[d][i]);
        } else {
            lemma_among(l, ns, k - 1, d, i);
            let j = choose|j: int| 0 <= j < before.len() && before[j] == l.lists[d][i];
            assert(all[j] == l.lists[d][i]);
        }
    }
}

/// The repeated fields above one of a level are of the levels before.
proof fn lemma_above(l: Layout, d: int, i: int, n: int)
    requires
        laid(l),
        0 <= d < l.lists.len(),
        0 <= i < l.lists[d].len(),
        0 <= n < l.lists[d][i].len() - 1,
        repeated_at(l.of, l.lists[d][i], n),
    ensures
        exists|f: int, j: int|
            0 <= f < d && 0 <= j < l.lists[f].len() && #[trigger] l.lists[f][j]
                == l.lists[d][i].take(n + 1),
    decreases d,
{
    let list = l.lists[d][i];
    lemma_list_level(l, d, i);
    let p = last_open(l.of, list, list.len() - 1);
    assert(p == stem_of(l.of, whole_of(list)));
    lemma_last_open(l.of, list, list.len() - 1);
    let up = list.take(p);
    assert(l.lists[d - 1].contains(up));
    let above = l.lists[d - 1];
    let j = choose|j: int| 0 <= j < above.len() && above[j] == up;
    if n + 1 < p {
        lemma_prefix(l.of, list, p);
        assert(repeated_at(l.of, up, n));
        lemma_above(l, d - 1, j, n);
        assert(up.take(n + 1) =~= list.take(n + 1));
    } else {
        assert(n + 1 == p);
        assert(l.lists[d - 1][j] == list.take(n + 1));
    }
}

/// The repeated fields are unnested each behind those above it.
pub(super) proof fn lemma_lists_closed(l: Layout, ns: int, k: int)
    requires
        laid(l),
        0 <= ns <= l.lists.len(),
        0 <= k <= many(l, ns),
    ensures
        closed(l.of, lists_at(l, ns, k)),
    decreases ns, k,
{
    if ns <= 0 {
    } else if k <= 0 {
        lemma_lists_closed(l, ns - 1, many(l, ns - 1));
    } else {
        let before = lists_at(l, ns, k - 1);
        let all = lists_at(l, ns, k);
        lemma_lists_closed(l, ns, k - 1);
        lemma_list_level(l, ns - 1, k - 1);
        assert forall|i: int| 0 <= i < all.len() implies is_list(l.of, #[trigger] all[i]) && forall|
            n: int,
        |
            0 <= n < all[i].len() - 1 && #[trigger] repeated_at(l.of, all[i], n) ==> all.take(
                i,
            ).contains(all[i].take(n + 1)) by {
            if i < before.len() {
                assert(all[i] == before[i]);
                assert(all.take(i) =~= before.take(i));
            } else {
                assert(all.take(i) =~= before);
                assert forall|n: int|
                    0 <= n < all[i].len() - 1 && #[trigger] repeated_at(
                        l.of,
                        all[i],
                        n,
                    ) implies all.take(i).contains(all[i].take(n + 1)) by {
                    lemma_above(l, ns - 1, k - 1, n);
                    let (f, j) = choose|f: int, j: int|
                        0 <= f < ns - 1 && 0 <= j < l.lists[f].len() && #[trigger] l.lists[f][j]
                            == all[i].take(n + 1);
                    lemma_among(l, ns, k - 1, f, j);
                }
            }
        }
    }
}

} // verus!
