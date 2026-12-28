//! Each plan node over two tables that are the same in the columns it asks
//! for: it gives the same, in the columns it is asked for.

use vstd::prelude::*;

use crate::aggregate::AggregateOf;
#[cfg(verus_keep_ghost)]
use crate::aggregate::aggregate;
use crate::demand::Columns;
#[cfg(verus_keep_ghost)]
use crate::demand::*;
#[cfg(verus_keep_ghost)]
use crate::each::{
    all, all_flat, all_of, all_there, below, hold_below, lemma_grouped, lemma_one, lemma_ordered,
    stand_below,
};
use crate::env::*;
#[cfg(verus_keep_ghost)]
use crate::heeds::*;
#[cfg(verus_keep_ghost)]
use crate::kept_columns::*;
#[cfg(verus_keep_ghost)]
use crate::keys::*;
use crate::keys::{By, Group, Groups, KeyedBy, Placed, Reads, Says, Sets};
#[cfg(verus_keep_ghost)]
use crate::lineage::{each_same, fates_near, tables_near};
#[cfg(verus_keep_ghost)]
use crate::merged_near::*;
#[cfg(verus_keep_ghost)]
use crate::nodes;
#[cfg(verus_keep_ghost)]
use crate::nodes::{apply, filter, hop, keep, merged, staying, union};
#[cfg(verus_keep_ghost)]
use crate::number::down;
#[cfg(verus_keep_ghost)]
use crate::reading::each_row_same;
use crate::value::*;
use crate::words::*;

verus! {

/// Tables near in some columns are in fewer.
pub proof fn fewer_near(a: Table, b: Table, columns: Columns, fewer: Columns)
    requires
        tables_near(a, b, columns),
        fewer.within(columns),
    ensures
        tables_near(a, b, fewer),
{
    assert forall|i: int| 0 <= i < a.len() implies near((#[trigger] a[i]).row, b[i].row, fewer)
        && a[i].behind == b[i].behind by {
        lemma_fewer(a[i].row, b[i].row, columns, fewer);
    }
}

/// The same rows of each.
pub proof fn those_near(a: Table, b: Table, rows: Seq<int>, columns: Columns)
    requires
        tables_near(a, b, columns),
        all(rows, below(a.len())),
    ensures
        tables_near(those(a, rows), those(b, rows), columns),
{
    hide(near);
    assert forall|k: int| 0 <= k < rows.len() implies near(
        (#[trigger] those(a, rows)[k]).row,
        those(b, rows)[k].row,
        columns,
    ) && those(a, rows)[k].behind == those(b, rows)[k].behind by {
        lemma_one(rows, below(a.len()), k);
        assert(near(a[rows[k]].row, b[rows[k]].row, columns));
    }
}

/// One table after another.
pub proof fn after_near(a: Table, b: Table, c: Table, d: Table, columns: Columns)
    requires
        tables_near(a, b, columns),
        tables_near(c, d, columns),
    ensures
        tables_near(a + c, b + d, columns),
{
    hide(near);
    assert forall|i: int| 0 <= i < (a + c).len() implies near(
        (#[trigger] (a + c)[i]).row,
        (b + d)[i].row,
        columns,
    ) && (a + c)[i].behind == (b + d)[i].behind by {
        if i < a.len() {
            assert((a + c)[i] == a[i]);
        } else {
            assert((a + c)[i] == c[i - a.len()]);
        }
    }
}

/// `each_row` of tables that are near, one by one.
pub proof fn each_row_near(
    n: nat,
    f: spec_fn(int) -> Fate<Table>,
    g: spec_fn(int) -> Fate<Table>,
    columns: Columns,
)
    requires
        forall|i: int| 0 <= i < n ==> fates_near(#[trigger] f(i), g(i), columns),
    ensures
        fates_near(each_row(n, f), each_row(n, g), columns),
    decreases n,
{
    hide(near);
    hide(tables_near);
    if n > 0 {
        each_row_near((n - 1) as nat, f, g, columns);
        assert(fates_near(f(n - 1), g(n - 1), columns));
        if let (Ok(a), Ok(b), Ok(c), Ok(d)) = (
            each_row((n - 1) as nat, f),
            each_row((n - 1) as nat, g),
            f(n - 1),
            g(n - 1),
        ) {
            after_near(a, b, c, d, columns);
        }
    } else {
        assert(tables_near(Seq::empty(), Seq::empty(), columns)) by {
            reveal(tables_near);
        }
    }
}

/// A predicate passes rows there are.
pub(crate) proof fn passing_below(says: Says, table: Table, rows: Seq<int>, at: Scope)
    requires
        all(rows, below(table.len())),
    ensures
        all_of(passing(says, table, rows, at), below(table.len())),
{
    let f = |k: int|
        match says(at.on(rows[k] as nat, table[rows[k]].row)) {
            Ok(crate::truth::Truth::True) => Ok(seq![rows[k]]),
            Ok(_) => Ok(Seq::empty()),
            Err(stop) => Err(stop),
        };
    assert forall|k: int| 0 <= k < rows.len() implies all_of(
        #[trigger] f(k),
        below(table.len()),
    ) by {
        lemma_one(rows, below(table.len()), k);
        reveal(all);
    }
    crate::each::all_each_row(rows.len(), f, below(table.len()));
}

/// `filter`.
pub proof fn filter_rows(says: Says, a: Table, b: Table, columns: Columns, own: Columns, at: Scope)
    requires
        heeds(says, own),
        tables_near(a, b, columns.and(own)),
    ensures
        fates_near(filter(a, says, at), filter(b, says, at), columns),
{
    hide(near);
    hide(passing);
    reveal(filter);
    fewer_near(a, b, columns.and(own), own);
    fewer_near(a, b, columns.and(own), columns);
    all_there(a);
    let rows = all_rows(a);
    assert(all_rows(b) =~= rows);
    assert forall|k: int| 0 <= k < rows.len() implies 0 <= #[trigger] rows[k] < a.len() by {}
    passing_near(says, own, a, b, rows, at);
    passing_below(says, a, rows, at);
    if let Ok(kept) = passing(says, a, rows, at) {
        those_near(a, b, kept, columns);
    }
}

/// The names a node sets.
pub open spec fn set_names<T>(of: Seq<(Text, T)>) -> ISet<Text> {
    ISet::new(|c: Text| exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).0 == c)
}

/// `map`.
#[verifier::spinoff_prover]
pub proof fn map_rows(
    sets: Sets,
    keep: Option<crate::module::Naming>,
    drop: crate::module::Naming,
    a: Table,
    b: Table,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(sets.map_values(|s: (Text, Reads)| s.1), own),
        tables_near(a, b, columns.but(set_names(sets)).among(staying_names(keep, drop)).and(own)),
    ensures
        fates_near(
            nodes::map(a, sets, keep, drop, at),
            nodes::map(b, sets, keep, drop, at),
            columns,
        ),
{
    hide(near);
    hide(read_all);
    hide(staying);
    hide(all_heed);
    reveal(nodes::map);
    let terms = sets.map_values(|s: (Text, Reads)| s.1);
    let left = columns.but(set_names(sets));
    let some = left.among(staying_names(keep, drop));
    let made = |t: Tuple, i: int|
        match read_all(terms, at.on(i as nat, t.row)) {
            Err(stop) => Err(stop),
            Ok(values) => Ok(
                seq![
                    Tuple {
                        row: over(
                            staying(t.row, keep, drop),
                            Seq::new(sets.len(), |k: int| (sets[k].0, values[k])),
                        ),
                        ..t
                    },
                ],
            ),
        };
    let f = |i: int| made(a[i], i);
    let g = |i: int| made(b[i], i);
    assert forall|i: int| 0 <= i < a.len() implies fates_near(#[trigger] f(i), g(i), columns) by {
        let (s, t) = (a[i].row, b[i].row);
        assert(near(s, t, some.and(own)));
        lemma_fewer(s, t, some.and(own), own);
        lemma_fewer(s, t, some.and(own), some);
        let here = at.on(i as nat, s);
        read_all_near(terms, own, here, s, t);
        assert(Scope { row: t, ..here } == at.on(i as nat, t));
        assert(Scope { row: s, ..here } == here);
        if let Ok(values) = read_all(terms, here) {
            let new = Seq::new(sets.len(), |k: int| (sets[k].0, values[k]));
            staying_near(s, t, keep, drop, left);
            assert forall|c: Text| #[trigger]
                left.names.contains(c) || !left.names.contains(c) by {}
            assert(columns.but(names_in(new)).within(left)) by {
                assert forall|c: Text| #[trigger]
                    columns.but(names_in(new)).names.contains(c) implies left.names.contains(c) by {
                    lemma_listed(new, c);
                    if set_names(sets).contains(c) {
                        let k = choose|k: int| 0 <= k < sets.len() && (#[trigger] sets[k]).0 == c;
                        assert(new[k].0 == c);
                    }
                }
            }
            let (x, y) = (staying(s, keep, drop), staying(t, keep, drop));
            lemma_fewer(x, y, left, columns.but(names_in(new)));
            over_near(x, y, new, columns);
        }
    }
    each_row_near(a.len(), f, g, columns);
    broadcast use each_row_same;

    assert(nodes::map(a, sets, keep, drop, at) == each_row(a.len(), f));
    assert(nodes::map(b, sets, keep, drop, at) == each_row(b.len(), g));
}

/// The rows of one input of a `union`, with its number.
pub open spec fn tagged_as(table: Table, tag: Option<Text>, i: int) -> Table {
    table.map_values(
        |t: Tuple|
            match tag {
                Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                None => t,
            },
    )
}

/// A `union` is those, one after another.
proof fn union_is(of: Seq<Table>, tag: Option<Text>)
    ensures
        union(of, tag) == Seq::new(of.len(), |i: int| tagged_as(of[i], tag, i)).flatten(),
{
    reveal(union);
    let made = Seq::new(
        of.len(),
        |i: int|
            of[i].map_values(
                |t: Tuple|
                    match tag {
                        Some(name) => Tuple { row: with(t.row, name, Value::Int(i)), ..t },
                        None => t,
                    },
            ),
    );
    assert(union(of, tag) == made.flatten());
    assert forall|i: int| 0 <= i < of.len() implies #[trigger] made[i] == tagged_as(
        of[i],
        tag,
        i,
    ) by {
        assert(made[i] =~= tagged_as(of[i], tag, i));
    }
    assert(made =~= Seq::new(of.len(), |i: int| tagged_as(of[i], tag, i)));
}

/// `union`.
pub proof fn union_rows(a: Seq<Table>, b: Seq<Table>, tag: Option<Text>, columns: Columns)
    requires
        a.len() == b.len(),
        forall|i: int|
            0 <= i < a.len() ==> tables_near(#[trigger] a[i], b[i], untagged(tag, columns)),
    ensures
        tables_near(union(a, tag), union(b, tag), columns),
{
    hide(near);
    reveal(union);
    let s = Seq::new(a.len(), |i: int| tagged_as(a[i], tag, i));
    let t = Seq::new(b.len(), |i: int| tagged_as(b[i], tag, i));
    assert forall|i: int| 0 <= i < a.len() implies tables_near(#[trigger] s[i], t[i], columns) by {
        assert(tables_near(a[i], b[i], untagged(tag, columns)));
        assert forall|k: int| 0 <= k < s[i].len() implies near(
            (#[trigger] s[i][k]).row,
            t[i][k].row,
            columns,
        ) && s[i][k].behind == t[i][k].behind by {
            assert(near(a[i][k].row, b[i][k].row, untagged(tag, columns)));
            if let Some(name) = tag {
                with_near(a[i][k].row, b[i][k].row, name, Value::Int(i), columns);
            }
        }
    }
    flat_near(s, t, columns);
    union_is(a, tag);
    union_is(b, tag);
    assert(s =~= Seq::new(a.len(), |i: int| tagged_as(a[i], tag, i)));
    assert(t =~= Seq::new(b.len(), |i: int| tagged_as(b[i], tag, i)));
}

/// What a `union` asks of its inputs.
pub open spec fn untagged(tag: Option<Text>, columns: Columns) -> Columns {
    match tag {
        Some(name) => columns.but(iset![name]),
        None => columns,
    }
}

/// Tables near, one by one, are so one after another.
pub proof fn flat_near(a: Seq<Table>, b: Seq<Table>, columns: Columns)
    requires
        a.len() == b.len(),
        forall|i: int| 0 <= i < a.len() ==> tables_near(#[trigger] a[i], b[i], columns),
    ensures
        tables_near(a.flatten(), b.flatten(), columns),
    decreases a.len(),
{
    hide(tables_near);
    if a.len() > 0 {
        let (s, t) = (a.drop_first(), b.drop_first());
        assert forall|i: int| 0 <= i < s.len() implies tables_near(
            #[trigger] s[i],
            t[i],
            columns,
        ) by {
            assert(s[i] == a[i + 1]);
        }
        flat_near(s, t, columns);
        assert(tables_near(a[0], b[0], columns));
        after_near(a[0], b[0], s.flatten(), t.flatten(), columns);
    } else {
        assert(tables_near(a.flatten(), b.flatten(), columns)) by {
            reveal(tables_near);
        }
    }
}

/// `keep`.
#[verifier::spinoff_prover]
pub proof fn keep_rows(
    e: Env,
    n: nat,
    per: KeyedBy,
    order: Seq<By>,
    ties: KeepTies,
    past: PastKeep,
    a: Table,
    b: Table,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(per.terms, own),
        order_heeds(order, own),
        tables_near(a, b, columns.and(own)),
    ensures
        fates_near(
            keep(e, a, n, per, order, ties, past, at),
            keep(e, b, n, per, order, ties, past, at),
            columns,
        ),
{
    hide(near);
    hide(ordered);
    hide(grouped_by);
    hide(all_heed);
    hide(order_heeds);
    hide(places);
    reveal(keep);
    fewer_near(a, b, columns.and(own), own);
    fewer_near(a, b, columns.and(own), columns);
    grouped_near(per, own, a, b, at.part(0), a.len());
    lemma_grouped(per, a, at.part(0), a.len());
    if let Ok(found) = grouped_by(per, a, at.part(0), a.len()) {
        those_near(a, b, found.alone, columns);
        let cut = |rows: Seq<Placed>|
            if rows.len() <= n {
                Ok(rows)
            } else {
                match past {
                    PastKeep::Fail => Err(Stop::Run),
                    PastKeep::Off => Err(Stop::Off),
                    PastKeep::Cut => if ties is All && n > 0 {
                        Ok(
                            rows.filter(
                                |p: Placed|
                                    !(places(
                                        order,
                                        p.place,
                                        rows[n - 1].place,
                                        order.len(),
                                    ) is After),
                            ),
                        )
                    } else {
                        Ok(rows.take(n as int))
                    },
                }
            };
        let f = |g: int|
            match ordered(e, order, a, found.groups[g].rows, at.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => cut(rows),
            };
        let h = |g: int|
            match ordered(e, order, b, found.groups[g].rows, at.part(1)) {
                Err(stop) => Err(stop),
                Ok(rows) => cut(rows),
            };
        assert forall|g: int| 0 <= g < found.groups.len() implies #[trigger] f(g) == h(g) && all_of(
            f(g),
            stand_below(a.len()),
        ) by {
            let rows = found.groups[g].rows;
            lemma_one(found.groups, hold_below(a.len()), g);
            ordered_near(e, order, own, a, b, rows, at.part(1));
            lemma_ordered(e, order, a, rows, at.part(1), a.len());
            if let Ok(rows) = ordered(e, order, a, rows, at.part(1)) {
                if n <= rows.len() {
                    crate::each::all_take(rows, n as int, stand_below(a.len()));
                }
                crate::each::all_kept(
                    rows,
                    |p: Placed| !(places(order, p.place, rows[n - 1].place, order.len()) is After),
                    stand_below(a.len()),
                );
            }
        }
        each_row_same(found.groups.len(), f, h);
        crate::each::all_each_row(found.groups.len(), f, stand_below(a.len()));
        broadcast use each_row_same;

        if let Ok(rows) = each_row(found.groups.len(), f) {
            let some = rows.map_values(|p: Placed| p.row);
            assert(all(some, below(a.len()))) by {
                reveal(all);
            }
            those_near(a, b, some, columns);
            after_near(
                those(a, found.alone),
                those(b, found.alone),
                those(a, some),
                those(b, some),
                columns,
            );
        }
    }
}

/// `hop`.
#[verifier::spinoff_prover]
pub proof fn hop_rows(
    time: Reads,
    size: int,
    step: int,
    origin: int,
    partial: DropKeep,
    run: Run,
    names: (Text, Text),
    a: Table,
    b: Table,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        heeds(time, own),
        tables_near(a, b, columns.but(iset![names.0, names.1]).and(own)),
    ensures
        fates_near(
            hop(a, time, size, step, origin, partial, run, names, at),
            hop(b, time, size, step, origin, partial, run, names, at),
            columns,
        ),
{
    hide(near);
    let some = columns.but(iset![names.0, names.1]);
    let starts = |when: int|
        {
            let (low, high) = (down(when - size - origin, step) + 1, down(when - origin, step));
            Seq::new(
                if high < low {
                    0
                } else {
                    (high - low + 1) as nat
                },
                |k: int| origin + (low + k) * step,
            ).filter(
                |start: int|
                    partial is Keep || ((run.start matches Some(s) ==> s <= start) && (
                    run.end matches Some(e) ==> start + size <= e)),
            )
        };
    let made = |t: Tuple, i: int|
        match time(at.on(i as nat, t.row)) {
            Err(stop) => Err(stop),
            Ok(v) => match one(v) {
                Value::Time(when) if step > 0 && size > 0 => Ok(
                    starts(when).map_values(
                        |start: int|
                            Tuple {
                                row: with(
                                    with(t.row, names.0, Value::Time(start)),
                                    names.1,
                                    Value::Time(start + size),
                                ),
                                ..t
                            },
                    ),
                ),
                _ => Ok(Seq::empty()),
            },
        };
    let f = |i: int| made(a[i], i);
    let g = |i: int| made(b[i], i);
    assert forall|i: int| 0 <= i < a.len() implies fates_near(#[trigger] f(i), g(i), columns) by {
        let (s, t) = (a[i].row, b[i].row);
        assert(near(s, t, some.and(own)));
        lemma_fewer(s, t, some.and(own), own);
        lemma_fewer(s, t, some.and(own), some);
        let here = at.on(i as nat, s);
        lemma_heeds(time, own, here, s, t);
        assert(Scope { row: t, ..here } == at.on(i as nat, t));
        assert(Scope { row: s, ..here } == here);
        assert forall|start: int|
            near(
                #[trigger] with(
                    with(s, names.0, Value::Time(start)),
                    names.1,
                    Value::Time(start + size),
                ),
                with(with(t, names.0, Value::Time(start)), names.1, Value::Time(start + size)),
                columns,
            ) by {
            let first = columns.but(iset![names.1]);
            assert(first.but(iset![names.0]).within(some));
            lemma_fewer(s, t, some, first.but(iset![names.0]));
            with_near(s, t, names.0, Value::Time(start), first);
            with_near(
                with(s, names.0, Value::Time(start)),
                with(t, names.0, Value::Time(start)),
                names.1,
                Value::Time(start + size),
                columns,
            );
        }
    }
    each_row_near(a.len(), f, g, columns);
    reveal(hop);
    broadcast use each_row_same;

    assert(hop(a, time, size, step, origin, partial, run, names, at) == each_row(a.len(), f));
    assert(hop(b, time, size, step, origin, partial, run, names, at) == each_row(b.len(), g));
}

/// What a plan gives of two outer rows.
pub open spec fn gives_near(
    f: spec_fn(Scope) -> Fate<Table>,
    g: spec_fn(Scope) -> Fate<Table>,
    columns: Columns,
) -> bool {
    forall|x: Scope| fates_near(#[trigger] f(x), g(x), columns)
}

/// What `apply` gives of one outer row: its parameters read, the plan run on
/// them, and each row found merged onto the outer one.
pub open spec fn applied_row(
    t: Tuple,
    i: int,
    f: spec_fn(Scope) -> Fate<Table>,
    params: Sets,
    left: bool,
    at: Scope,
) -> Fate<Table> {
    let here = at.on(i as nat, t.row);
    match set(Seq::empty(), params, here.part(0)) {
        Err(stop) => Err(stop),
        Ok(given) => match f(Scope { row: Seq::empty(), ..here.part(1).given(given) }) {
            Err(stop) => Err(stop),
            Ok(found) => Ok(
                if found.len() == 0 && left {
                    seq![t]
                } else {
                    found.map_values(
                        |r: Tuple|
                            Tuple { row: merged(t.row, r.row), behind: t.behind.union(r.behind) },
                    )
                },
            ),
        },
    }
}

/// `apply`, for one outer row of each table.
#[verifier::spinoff_prover]
proof fn apply_row_near(
    inner: spec_fn(Scope) -> Fate<Table>,
    other: spec_fn(Scope) -> Fate<Table>,
    params: Sets,
    left: bool,
    s: Tuple,
    t: Tuple,
    i: int,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(params.map_values(|s: (Text, Reads)| s.1), own),
        gives_near(inner, other, columns),
        near(s.row, t.row, columns.and(own)),
        s.behind == t.behind,
    ensures
        fates_near(
            applied_row(s, i, inner, params, left, at),
            applied_row(t, i, other, params, left, at),
            columns,
        ),
{
    hide(near);
    hide(read_all);
    hide(merged);
    hide(all_heed);
    lemma_fewer(s.row, t.row, columns.and(own), own);
    lemma_fewer(s.row, t.row, columns.and(own), columns);
    let here = at.on(i as nat, s.row);
    let there = at.on(i as nat, t.row);
    read_all_near(params.map_values(|s: (Text, Reads)| s.1), own, here.part(0), s.row, t.row);
    assert(Scope { row: s.row, ..here.part(0) } == here.part(0));
    assert(Scope { row: t.row, ..here.part(0) } == there.part(0));
    if let Ok(given) = set(Seq::empty(), params, here.part(0)) {
        let x = Scope { row: Seq::empty(), ..here.part(1).given(given) };
        assert(x == Scope { row: Seq::empty(), ..there.part(1).given(given) });
        assert(fates_near(inner(x), other(x), columns));
        if let (Ok(found), Ok(more)) = (inner(x), other(x)) {
            assert forall|m: int| 0 <= m < found.len() implies near(
                #[trigger] merged(s.row, found[m].row),
                merged(t.row, more[m].row),
                columns,
            ) by {
                assert(near(found[m].row, more[m].row, columns));
                merged_near(s.row, t.row, found[m].row, more[m].row, columns);
            }
        }
    }
}

/// `apply` is its rows' answers, in order, when it does not stop at `max`.
#[verifier::spinoff_prover]
proof fn apply_as_rows(
    e: Env,
    table: Table,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    at: Scope,
    rows: Seq<int>,
)
    requires
        !((max matches Some(most) && most < table.len()) && past == Some(PastApply::Fail)),
        rows == if max matches Some(most) && most < table.len() {
            shuffled(e, at.site.at(Crumb::Part(0)), all_rows(table)).take(max->0 as int)
        } else {
            all_rows(table)
        },
    ensures
        apply(e, table, params, inner, left, max, past, at) == each_row(
            rows.len(),
            |k: int| applied_row(table[rows[k]], rows[k], inner, params, left, at),
        ),
{
    reveal(apply);
    broadcast use each_row_same;

}

/// `apply`.
#[verifier::spinoff_prover]
pub proof fn apply_rows(
    e: Env,
    params: Sets,
    inner: spec_fn(Scope) -> Fate<Table>,
    other: spec_fn(Scope) -> Fate<Table>,
    left: bool,
    max: Option<nat>,
    past: Option<PastApply>,
    a: Table,
    b: Table,
    columns: Columns,
    own: Columns,
    at: Scope,
)
    requires
        all_heed(params.map_values(|s: (Text, Reads)| s.1), own),
        gives_near(inner, other, columns),
        tables_near(a, b, columns.and(own)),
    ensures
        fates_near(
            apply(e, a, params, inner, left, max, past, at),
            apply(e, b, params, other, left, max, past, at),
            columns,
        ),
{
    hide(near);
    hide(read_all);
    hide(merged);
    hide(all_heed);
    let over_it = max matches Some(most) && most < a.len();
    let rows = if over_it {
        shuffled(e, at.site.at(Crumb::Part(0)), all_rows(a)).take(max->0 as int)
    } else {
        all_rows(a)
    };
    all_there(a);
    assert(all_rows(b) =~= all_rows(a));
    if over_it {
        crate::each::all_shuffled(e, at.site.at(Crumb::Part(0)), all_rows(a), below(a.len()));
        crate::each::all_take(
            shuffled(e, at.site.at(Crumb::Part(0)), all_rows(a)),
            max->0 as int,
            below(a.len()),
        );
    }
    let f = |k: int| applied_row(a[rows[k]], rows[k], inner, params, left, at);
    let g = |k: int| applied_row(b[rows[k]], rows[k], other, params, left, at);
    assert forall|k: int| 0 <= k < rows.len() implies fates_near(
        #[trigger] f(k),
        g(k),
        columns,
    ) by {
        lemma_one(rows, below(a.len()), k);
        let i = rows[k];
        assert(near(a[i].row, b[i].row, columns.and(own)) && a[i].behind == b[i].behind);
        apply_row_near(inner, other, params, left, a[i], b[i], i, columns, own, at);
    }
    each_row_near(rows.len(), f, g, columns);
    broadcast use each_row_same;

    if !(over_it && past == Some(PastApply::Fail)) {
        apply_as_rows(e, a, params, inner, left, max, past, at, rows);
        apply_as_rows(e, b, params, other, left, max, past, at, rows);
    } else {
        reveal(apply);
    }
}

} // verus!
