//! `split()` of an array that is one column: what its meaning rules out, so that a
//! theorem of it says something.
//!
//! An event whose array has two elements gives two events, whatever order they stand in,
//! and each has in `_index` the place of the element that it has.
//!
//! The meaning's half of the lowering of such an array is proved too: runs that are the
//! pieces of their events are the stage of the meaning ([`lemma_listed_behind`]), and the
//! row that the module's nodes make of an element has in every field but those inside the
//! array what the piece has ([`lemma_piece_row`]), or, for an empty list that is kept,
//! what the event had ([`lemma_kept_row`]). Such a row is sound in the layout behind the
//! split ([`lemma_remade_sound`]). No node is shown to make these rows yet.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_semantics::demand::lemma_place;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, column, holds, one, own, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Call;

#[cfg(verus_keep_ghost)]
use crate::told::plans::Ground;

#[cfg(verus_keep_ghost)]
use super::super::super::held::{laid_out, numeral};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{
    Layout, column_of, field, index_of, last_open, list_column, list_of, numbered, read,
};
#[cfg(verus_keep_ghost)]
use super::super::super::seen::one_string;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::arrays::{
    in_any_order, listed_run, reordered, split_args, split_lists, split_means, unnumbered,
    values_end,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::named::{agree_on, on_named, query_name};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::rows::{
    each_or_none, ends_at, goes_on, has_element, piece, pieces_of, split, within,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events, nth, there};
#[cfg(verus_keep_ghost)]
use super::super::columns::{
    lemma_columns_apart, lemma_nothing_below, lemma_own_columns, lemma_reads, no_dot, settled,
};
#[cfg(verus_keep_ghost)]
use super::super::layouts::of_the_event;
#[cfg(verus_keep_ghost)]
use super::super::sort_nodes::any_order;
#[cfg(verus_keep_ghost)]
use super::super::{Shape, Stage, asked, behind, event_of, flat, flows, sound};
#[cfg(verus_keep_ghost)]
use super::expands::{expands_by, lemma_expand_behind, runs_of, said_of};
#[cfg(verus_keep_ghost)]
use super::pieces::{lemma_runs_agree, same_named};
#[cfg(verus_keep_ghost)]
use crate::made::says_plan;
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Names, has_plans};

verus! {

/// What `split()` of an array that is one column may make of one event, as far as the
/// named fields go: a piece for each value, and for an event without one, nothing or the
/// event.
pub(in crate::cql) open spec fn listed_does(array: Text, named: spec_fn(Text) -> bool) -> spec_fn(
    Ground,
    Event,
    Events,
) -> bool {
    |g: Ground, x: Event, run: Events|
        {
            ||| unnumbered(x, array)
            ||| exists|n: nat|
                {
                    &&& #[trigger] values_end(x, array, n)
                    &&& n > 0 ==> run.len() == n && forall|k: int|
                        0 <= k < n ==> same_named(
                            #[trigger] run[k],
                            piece(x, array, k as nat),
                            named,
                        )
                    &&& n == 0 ==> run.len() == 0 || (run.len() == 1 && same_named(
                        run[0],
                        x,
                        named,
                    ))
                }
        }
}

/// What the meaning states of some events has, in the named fields, what their runs have.
pub(super) proof fn lemma_listed_said(array: Text, named: spec_fn(Text) -> bool)
    ensures
        said_of(listed_does(array, named), split_lists(array), named),
{
    let does = listed_does(array, named);
    let base = split_lists(array);
    assert forall|g: Ground, before: Events, runs: Seq<Events>| #[trigger]
        runs_of(does, g, before, runs) implies exists|made: Events| #[trigger]
        base(g, before, made) && agree_on(made, runs.flatten(), named) by {
        let count = |i: int|
            choose|n: nat|
                {
                    &&& #[trigger] values_end(before[i], array, n)
                    &&& n > 0 ==> runs[i].len() == n && forall|k: int|
                        0 <= k < n ==> same_named(
                            #[trigger] runs[i][k],
                            piece(before[i], array, k as nat),
                            named,
                        )
                    &&& n == 0 ==> runs[i].len() == 0 || (runs[i].len() == 1 && same_named(
                        runs[i][0],
                        before[i],
                        named,
                    ))
                };
        let parts = Seq::new(
            before.len(),
            |i: int|
                if unnumbered(before[i], array) {
                    runs[i]
                } else if count(i) > 0 {
                    Seq::new(count(i), |k: int| piece(before[i], array, k as nat))
                } else if runs[i].len() == 0 {
                    Seq::empty()
                } else {
                    seq![before[i]]
                },
        );
        assert forall|i: int| 0 <= i < before.len() implies listed_run(
            array,
            before[i],
            #[trigger] parts[i],
        ) && agree_on(parts[i], runs[i], named) by {
            let x = before[i];
            assert(does(g, x, runs[i]));
            if !unnumbered(x, array) {
                let n = count(i);
                assert(values_end(x, array, n) && (n > 0 ==> runs[i].len() == n) && (n == 0
                    ==> runs[i].len() <= 1));
                assert forall|k: int, name: Text|
                    0 <= k < parts[i].len() && name.len() > 0 && #[trigger] named(name) implies (
                #[trigger] parts[i][k])(name) == runs[i][k](name) by {
                    if n > 0 {
                        assert(parts[i][k] == piece(x, array, k as nat));
                        assert(same_named(runs[i][k], piece(x, array, k as nat), named));
                    } else {
                        assert(parts[i][k] == x);
                        assert(same_named(runs[i][0], x, named));
                    }
                }
            }
        }
        lemma_runs_agree(parts, runs, named);
        let made = parts.flatten();
        assert(base(g, before, made));
    }
}

/// A node whose runs are these pieces is a flow behind `split()`'s meaning of an array
/// that is one column.
pub(in crate::cql) proof fn lemma_listed_behind(
    j: formal::Json,
    input: formal::Json,
    names: Names,
    s: Shape,
    t: Shape,
    may: spec_fn(Ground, Events) -> bool,
    array: Text,
    named: spec_fn(Text) -> bool,
)
    requires
        flows(input, names, s, may),
        t.by == any_order(),
        forall|w: World, p: means::Plan| #[trigger]
            says_plan(j, p) && #[trigger] has_plans(w, names) ==> expands_by(
                w,
                p,
                input,
                Shape { by: any_order(), ..s },
                t,
                listed_does(array, named),
            ),
    ensures
        flows(j, names, t, behind(may, on_named(in_any_order(split_lists(array)), named))),
{
    lemma_listed_said(array, named);
    lemma_expand_behind(
        j,
        input,
        names,
        s,
        t,
        may,
        listed_does(array, named),
        split_lists(array),
        named,
    );
}

/// The stage of [`lemma_listed_behind`] is one that `split()` means.
pub(in crate::cql) proof fn lemma_listed_meant(query: Text, cols: Layout, call: Call, array: Text)
    requires
        split_args(call) == Some(array),
        cols.lists.contains(list_column(array)),
    ensures
        split_means(
            query,
            cols,
            call,
            on_named(in_any_order(split_lists(array)), |name: Text| query_name(query, name)),
        ),
{
}

// ---- The rows
/// Whether a name is that of a field inside an array, an element or a member: `a[0]`,
/// `a.b`.
pub(in crate::cql) open spec fn inside(array: Text, name: Text) -> bool {
    &&& array.len() < name.len()
    &&& name.take(array.len() as int) == array
    &&& (name[array.len() as int] == '[' || name[array.len() as int] == '.')
}

/// Whether a column goes: the list itself, and every column that begins with the array's
/// and `[`.
pub(in crate::cql) open spec fn goes(array: Text, c: Text) -> bool {
    let head = column_of(array) + seq!['['];
    c == list_column(array) || (head.len() <= c.len() && c.take(head.len() as int) == head)
}

/// Whether the nodes of the lowering make `new` of `row`, with these in the columns of the
/// array, of `_index` and of `@id`.
pub(in crate::cql) open spec fn remade(
    row: Record,
    new: Record,
    array: Text,
    value: Value,
    place: Value,
    id: Value,
) -> bool {
    forall|c: Text|
        !own(c) || of_the_event(c) ==> #[trigger] value_at(new, c) == if c == column_of(array) {
            value
        } else if c == "_index"@ {
            place
        } else if c == "@id"@ {
            id
        } else if goes(array, c) {
            Value::Missing
        } else {
            value_at(row, c)
        }
}

/// The layout behind them.
pub(in crate::cql) open spec fn split_cols(cols: Layout, array: Text) -> Layout {
    Layout {
        made: cols.made.insert(column_of(array)).insert("_index"@),
        numbers: cols.numbers.remove(column_of(array)),
        lists: cols.lists.remove(list_column(array)),
        ..cols
    }
}

/// What the lemmas of a row need of the array and of the rows that it is split in.
pub(in crate::cql) open spec fn splittable(cols: Layout, array: Text) -> bool {
    &&& cols.changed
    &&& cols.elements == Map::<Text, Text>::empty()
    &&& array.len() > 0
    &&& array[0] != '$' && array[0] != '@' && array[0] != '#'
    &&& array.last() != ']'
    &&& array != "_index"@
    &&& !cols.lists.contains(column_of(array))
    &&& !cols.lists.contains("_index"@)
}

/// The last `[` of a name is in it.
proof fn lemma_open_in(name: Text)
    ensures
        -1 <= last_open(name) < name.len(),
    decreases name.len(),
{
    if name.len() > 0 && name.last() != '[' {
        lemma_open_in(name.drop_last());
    }
}

/// A column that begins with the array's and `[` is that of a field inside it.
proof fn lemma_goes_inside(array: Text, name: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        name.len() > 0,
        goes(array, column_of(name)) || column_of(name) == column_of(array),
    ensures
        name == array || inside(array, name),
{
    let head = column_of(array) + seq!['['];
    assert(column_of(array) == array);
    lemma_columns_apart(name, array);
    if column_of(name) != column_of(array) {
        assert(goes(array, column_of(name)));
        let c = column_of(name);
        assert(head.len() <= c.len() && c.take(head.len() as int) == head) by {
            if c == list_column(array) {
                assert(c.take(head.len() as int) =~= head);
            }
        }
        assert(c[0] == head[0]) by {
            assert(c.take(head.len() as int)[0] == c[0]);
        }
        assert(c == name) by {
            if name[0] == '$' {
                assert(c[0] == '$');
            }
        }
        assert(name.take(array.len() as int) =~= head.take(array.len() as int));
        assert(head.take(array.len() as int) =~= array);
        assert(name[array.len() as int] == c.take(head.len() as int)[array.len() as int]);
    }
}

/// The column of another field than the array's, outside it, stays.
pub(in crate::cql) proof fn lemma_column_stays(array: Text, name: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        name.len() > 0,
        name != array,
        !inside(array, name),
        name != "_index"@,
        name != "@id"@,
    ensures
        !own(column_of(name)),
        column_of(name) != column_of(array),
        column_of(name) != "_index"@,
        column_of(name) != "@id"@,
        !goes(array, column_of(name)),
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    lemma_columns_apart(name, array);
    lemma_columns_apart(name, "_index"@);
    lemma_columns_apart(name, "@id"@);
    assert(column_of("_index"@) == "_index"@);
    assert(column_of("@id"@) == "@id"@);
    if goes(array, column_of(name)) {
        lemma_goes_inside(array, name);
    }
}

/// So does the event's time.
proof fn lemma_time_stays(array: Text)
    requires
        array.len() > 0,
        array[0] != '$',
    ensures
        "$time"@ != column_of(array),
        !goes(array, "$time"@),
        "$time"@ != "_index"@,
        "$time"@ != "@id"@,
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    reveal_strlit("$time");
    let time = "$time"@;
    assert(column_of(array) == array);
    assert(time[0] == '$');
    let head = column_of(array) + seq!['['];
    assert(head[0] == array[0]);
    if head.len() <= time.len() && time.take(head.len() as int) == head {
        assert(time.take(head.len() as int)[0] == time[0]);
    }
    assert(list_column(array)[0] == array[0]);
}

/// So does the column of another list.
proof fn lemma_list_stays(array: Text, base: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        array.last() != ']',
        base != array,
        !(goes(array, list_column(base))),
    ensures
        !own(list_column(base)),
        list_column(base) != column_of(array),
        list_column(base) != "_index"@,
        list_column(base) != "@id"@,
        list_column(base) != list_column(array),
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    let c = column_of(base);
    let l = list_column(base);
    lemma_columns_apart(base, array);
    assert(column_of(array) == array);
    assert(l == c + seq!['[', ']']);
    assert(l.last() == ']');
    assert("_index"@.last() == 'x');
    assert("@id"@.last() == 'd');
    assert(l != list_column(array)) by {
        if l == list_column(array) {
            assert(c =~= l.take(c.len() as int));
            assert(array =~= list_column(array).take(array.len() as int));
        }
    }
    assert(!own(l)) by {
        assert(!own(c));
        if c.len() > 0 {
            assert(l[0] == c[0]);
            if c.len() > 1 {
                assert(l[1] == c[1]);
            }
        }
    }
}

/// The column of a list that a name outside the array is an element of stays.
proof fn lemma_element_column(array: Text, name: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        array.last() != ']',
        !inside(array, name),
        0 <= last_open(name),
    ensures
        name.take(last_open(name)) != array,
        !goes(array, list_column(name.take(last_open(name)))),
{
    lemma_open_in(name);
    lemma_open_at(name);
    let at = last_open(name);
    let base = name.take(at);
    if base == array {
        assert(name[at] == '[');
        assert(inside(array, name));
    }
    if goes(array, list_column(base)) {
        let l = list_column(base);
        let c = column_of(base);
        let head = column_of(array) + seq!['['];
        lemma_columns_apart(base, array);
        assert(column_of(array) == array);
        if l == list_column(array) {
            assert(c =~= l.take(c.len() as int));
            assert(array =~= list_column(array).take(array.len() as int));
        } else {
            assert(head.len() <= l.len() && l.take(head.len() as int) == head);
            if head.len() <= c.len() {
                assert(c.take(head.len() as int) =~= l.take(head.len() as int));
                assert(goes(array, c));
                assert(base.len() > 0);
                lemma_goes_inside(array, base);
                lemma_inside_longer(array, name, at);
            } else {
                // The head ends in the `[]` of the list's column.
                assert(head.last() == '[');
                assert(head[head.len() - 1] == l.take(head.len() as int)[head.len() - 1]);
                if head.len() == c.len() + 1 {
                    assert(array =~= c) by {
                        assert(l.take(c.len() as int) =~= c);
                        assert(head.take(c.len() as int) =~= array);
                    }
                } else {
                    assert(l[head.len() - 1] == ']');
                }
            }
        }
    }
}

/// The last `[` of a name holds it.
proof fn lemma_open_at(name: Text)
    ensures
        0 <= last_open(name) < name.len() ==> name[last_open(name)] == '[',
    decreases name.len(),
{
    if name.len() > 0 && name.last() != '[' {
        lemma_open_at(name.drop_last());
        lemma_open_in(name.drop_last());
    }
}

/// What a name starts with is inside the array, so is the name.
proof fn lemma_inside_longer(array: Text, name: Text, at: int)
    requires
        0 <= at <= name.len(),
        name.take(at) == array || inside(array, name.take(at)),
        at < name.len(),
        name[at] == '[',
    ensures
        inside(array, name),
{
    let base = name.take(at);
    if base == array {
        assert(name.take(array.len() as int) =~= array);
    } else {
        assert(name.take(array.len() as int) =~= base.take(array.len() as int));
        assert(name[array.len() as int] == base[array.len() as int]);
    }
}

/// A name outside the array is an element of the same list as before, and stands for a
/// column that is a list as before.
proof fn lemma_lists_stay(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    name: Text,
)
    requires
        splittable(cols, array),
        !inside(array, name),
        name != array,
        name.len() > 0,
    ensures
        list_of(asked(g, query, split_cols(cols, array), new), name) == list_of(
            asked(g, query, cols, row),
            name,
        ),
        split_cols(cols, array).lists.contains(column_of(name)) == cols.lists.contains(
            column_of(name),
        ),
{
    hide(inside);
    hide(numbered);
    let (q, r) = (asked(g, query, cols, row), asked(g, query, split_cols(cols, array), new));
    if 0 <= last_open(name) {
        lemma_element_column(array, name);
        let base = name.take(last_open(name));
        lemma_list_stays(array, base);
        assert(r.cols.lists.contains(list_column(base)) == q.cols.lists.contains(
            list_column(base),
        ));
    }
    assert(column_of(name) != list_column(array)) by {
        lemma_list_column_apart(array, name);
    }
}

/// The column of a name outside the array is not the array's list.
proof fn lemma_list_column_apart(array: Text, name: Text)
    requires
        array.len() > 0,
        array[0] != '$',
        !inside(array, name),
        name.len() > 0,
    ensures
        column_of(name) != list_column(array),
{
    if column_of(name) == list_column(array) {
        assert(column_of(array) == array);
        assert(goes(array, column_of(name)));
        lemma_goes_inside(array, name);
        assert(name == array);
        assert(column_of(name) == name);
    }
}

/// In a flat row, a column of the query's, or one without a dot, is what stands under its
/// name, before and behind a dot.
proof fn lemma_column_at(row: Record, c: Text)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        !own(c),
    ensures
        column(Value::Map(row), c) == value_at(row, c),
{
    reveal(column);
    assert forall|at: int| 0 < at < c.len() && c[at] == '.' implies flat(
        #[trigger] value_at(row, c.take(at)),
    ) by {
        let first = c.take(at);
        assert(first[0] == c[0]);
        if c[0] == '$' {
            assert(c[1] == '$');
            assert(first[1] == c[1]);
        }
        assert(!own(first));
    }
    lemma_place(row, c);
    if !holds(row, c) {
        lemma_nothing_below(row, c, c.len());
    }
}

/// The row that the nodes make of a sound row is flat as it was.
proof fn lemma_remade_flat(
    row: Record,
    new: Record,
    array: Text,
    value: Value,
    place: Value,
    id: Value,
)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        remade(row, new, array, value, place, id),
        flat(value),
        flat(place),
        flat(id),
    ensures
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(new, c)),
{
    hide(goes);
    assert forall|c: Text| !own(c) implies flat(#[trigger] value_at(new, c)) by {
        assert(flat(value_at(row, c)));
    }
}

/// A column that the two rows have alike reads alike.
proof fn lemma_same_column(
    g: Ground,
    query: Text,
    cols: Layout,
    after: Layout,
    row: Record,
    new: Record,
    c: Text,
)
    requires
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(new, c)),
        value_at(new, c) == value_at(row, c),
        !own(c) || forall|i: int| 0 <= i < c.len() ==> c[i] != '.',
    ensures
        read(asked(g, query, after, new), c) == read(asked(g, query, cols, row), c),
{
    lemma_reads(g, query, cols, row, c);
    lemma_reads(g, query, after, new, c);
}

/// Every field but those of the array, of `_index` and of `@id` is what it was.
proof fn lemma_other_field(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    value: Value,
    place: Value,
    id: Value,
    name: Text,
)
    requires
        splittable(cols, array),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        remade(row, new, array, value, place, id),
        flat(value),
        flat(place),
        flat(id),
        name.len() > 0,
        name != array,
        !inside(array, name),
        name != "_index"@,
        name != "@id"@,
    ensures
        field(asked(g, query, split_cols(cols, array), new), name) == field(
            asked(g, query, cols, row),
            name,
        ),
{
    hide(inside);
    hide(goes);
    hide(numbered);
    hide(index_of);
    hide(list_of);
    hide(read);
    hide(remade);
    let after = split_cols(cols, array);
    let (q, r) = (asked(g, query, cols, row), asked(g, query, after, new));
    let c = column_of(name);
    lemma_remade_flat(row, new, array, value, place, id);
    lemma_column_stays(array, name);
    lemma_time_stays(array);
    lemma_lists_stay(g, query, cols, row, new, array, name);
    assert(value_at(new, c) == value_at(row, c) && value_at(new, "$time"@) == value_at(
        row,
        "$time"@,
    )) by {
        reveal(remade);
        assert(of_the_event("$time"@));
    }
    assert(r.cols.made.contains(c) == q.cols.made.contains(c));
    lemma_same_column(g, query, cols, after, row, new, c);
    assert(no_dot("$time"@)) by {
        lemma_own_columns();
    }
    lemma_same_column(g, query, cols, after, row, new, "$time"@);
    if list_of(q, name) is Some {
        lemma_of_list(g, query, cols, row, array, name);
        let l = list_column(list_of(q, name)->0);
        assert(value_at(new, l) == value_at(row, l)) by {
            reveal(remade);
        }
        lemma_column_at(row, l);
        lemma_column_at(new, l);
    }
}

/// The list that a name outside the array is an element of has a column that stays.
proof fn lemma_of_list(g: Ground, query: Text, cols: Layout, row: Record, array: Text, name: Text)
    requires
        splittable(cols, array),
        !inside(array, name),
        list_of(asked(g, query, cols, row), name) is Some,
    ensures
        ({
            let l = list_column(list_of(asked(g, query, cols, row), name)->0);
            &&& !own(l)
            &&& l != column_of(array)
            &&& l != "_index"@
            &&& l != "@id"@
            &&& !goes(array, l)
        }),
{
    hide(inside);
    hide(numbered);
    lemma_element_column(array, name);
    lemma_list_stays(array, name.take(last_open(name)));
}

/// A field of a name that is no element reads its column, where the rows are no longer
/// the events of the search.
pub(super) proof fn lemma_plain_field(g: Ground, query: Text, cols: Layout, row: Record, name: Text)
    requires
        cols.changed,
        cols.elements == Map::<Text, Text>::empty(),
        !cols.lists.contains(column_of(name)),
        name.len() > 0,
        name.last() != ']',
        name != "@timestamp"@,
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
    ensures
        event_of(g, query, cols, row)(name) == one(value_at(row, column_of(name))),
{
    hide(index_of);
    hide(numbered);
    hide(read);
    let q = asked(g, query, cols, row);
    lemma_columns_apart(name, name);
    assert(list_of(q, name) is None);
    assert(field(q, name) == read(q, column_of(name)));
    lemma_reads(g, query, cols, row, column_of(name));
}

/// So does the time that it came in.
proof fn lemma_arrival_stays(array: Text)
    requires
        array.len() > 0,
        array[0] != '$',
    ensures
        "$arrived"@ != column_of(array),
        !goes(array, "$arrived"@),
        "$arrived"@ != "_index"@,
        "$arrived"@ != "@id"@,
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    reveal_strlit("$arrived");
    let came = "$arrived"@;
    assert(column_of(array) == array);
    assert(came[0] == '$');
    let head = column_of(array) + seq!['['];
    assert(head[0] == array[0]);
    if head.len() <= came.len() && came.take(head.len() as int) == head {
        assert(came.take(head.len() as int)[0] == came[0]);
    }
    assert(list_column(array)[0] == array[0]);
}

/// The row that the nodes make of a sound row is sound behind them, where the values that
/// they set are ones that a field holds.
pub(in crate::cql) proof fn lemma_remade_sound(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    value: Value,
    place: Value,
    id: Value,
)
    requires
        splittable(cols, array),
        sound(g, query, cols, row),
        remade(row, new, array, value, place, id),
        flat(value) && one_string(value),
        flat(place) && one_string(place),
        flat(id) && one_string(id),
        cols.numbers.contains("_index"@) ==> numeral(one(place)) || one(place) is Missing,
        cols.numbers.contains("@id"@) ==> numeral(one(id)) || one(id) is Missing,
    ensures
        sound(g, query, split_cols(cols, array), new),
{
    hide(goes);
    let after = split_cols(cols, array);
    lemma_set_names();
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    lemma_remade_flat(row, new, array, value, place, id);
    lemma_time_stays(array);
    lemma_arrival_stays(array);
    assert(value_at(new, "$time"@) == value_at(row, "$time"@));
    assert(value_at(new, "$arrived"@) == value_at(row, "$arrived"@));
    let (q, r) = (asked(g, query, cols, row), asked(g, query, after, new));
    assert(laid_out(q));
    assert forall|n: Text| #[trigger] after.numbers.contains(n) implies (numeral(read(r, n))
        || read(r, n) is Missing) && after.made.contains(n) && !after.lists.contains(n) by {
        assert(cols.numbers.contains(n) && n != column_of(array));
        assert(!own(n));
        assert(cols.made.contains(n) && !cols.lists.contains(n));
        lemma_column_at(new, n);
        lemma_column_at(row, n);
        assert(read(r, n) == one(value_at(new, n)));
        assert(read(q, n) == one(value_at(row, n)));
        assert(numeral(read(q, n)) || read(q, n) is Missing);
        if n != "_index"@ && n != "@id"@ && !goes(array, n) {
            assert(value_at(new, n) == value_at(row, n));
        }
    }
    assert(laid_out(r));
    assert forall|c: Text| !own(c) && !after.lists.contains(c) implies one_string(
        #[trigger] value_at(new, c),
    ) by {
        if c != column_of(array) && c != "_index"@ && c != "@id"@ {
            if goes(array, c) {
                assert(value_at(new, c) == Value::Missing);
            } else {
                assert(c != list_column(array)) by {
                    reveal(goes);
                }
                assert(!cols.lists.contains(c));
                assert(value_at(new, c) == value_at(row, c));
            }
        }
    }
}

/// What the piece of an event has in the fields that are not inside the array.
proof fn lemma_piece_says(x: Event, array: Text, k: nat, name: Text)
    requires
        array.len() > 0,
        array[0] != '@',
        array != "_index"@,
        there(x(nth(array, k))),
        name.len() > 0,
        !inside(array, name),
    ensures
        name == array ==> piece(x, array, k)(name) == x(nth(array, k)),
        name == "_index"@ ==> piece(x, array, k)(name) == Value::Int(k as int),
        name != array && name != "_index"@ && name != "@id"@ ==> piece(x, array, k)(name) == x(
            name,
        ),
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    let rest = name.skip(array.len() as int);
    if name == array {
        assert(name[0] != "@id"@[0]);
        assert(name.take(array.len() as int) =~= array);
        assert(rest =~= Seq::<char>::empty());
        assert(within(array, k, rest) =~= nth(array, k));
    } else if array.len() <= name.len() && name.take(array.len() as int) == array && goes_on(rest) {
        if rest.len() == 0 {
            assert(name =~= array);
        } else {
            assert(rest[0] == name[array.len() as int]);
        }
    }
}

/// The names that the nodes set are plain ones.
pub(super) proof fn lemma_set_names()
    ensures
        "_index"@.len() > 0 && "_index"@.last() != ']' && "_index"@ != "@timestamp"@,
        "@id"@.len() > 0 && "@id"@.last() != ']' && "@id"@ != "@timestamp"@,
        column_of("_index"@) == "_index"@,
        column_of("@id"@) == "@id"@,
        !own("_index"@),
        !own("@id"@),
        "_index"@ != "@id"@,
{
    reveal_strlit("_index");
    reveal_strlit("@id");
    reveal_strlit("@timestamp");
}

/// The row of an element has in every field but those inside the array what the piece of
/// the event has.
pub(in crate::cql) proof fn lemma_piece_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    k: nat,
    name: Text,
)
    requires
        splittable(cols, array),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
        there(event_of(g, query, cols, row)(nth(array, k))),
        remade(
            row,
            new,
            array,
            event_of(g, query, cols, row)(nth(array, k)),
            Value::Int(k as int),
            piece(event_of(g, query, cols, row), array, k)("@id"@),
        ),
        settled(event_of(g, query, cols, row)(nth(array, k))),
        settled(piece(event_of(g, query, cols, row), array, k)("@id"@)),
        !cols.lists.contains("@id"@),
        name.len() > 0,
        !inside(array, name),
    ensures
        event_of(g, query, split_cols(cols, array), new)(name) == piece(
            event_of(g, query, cols, row),
            array,
            k,
        )(name),
{
    hide(goes);
    hide(inside);
    hide(piece);
    hide(field);
    hide(nth);
    let x = event_of(g, query, cols, row);
    let v = x(nth(array, k));
    let id = piece(x, array, k)("@id"@);
    let after = split_cols(cols, array);
    let place = Value::Int(k as int);
    lemma_set_names();
    lemma_piece_says(x, array, k, name);
    lemma_remade_flat(row, new, array, v, place, id);
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    assert(array != "@timestamp"@) by {
        reveal_strlit("@timestamp");
        assert("@timestamp"@[0] == '@');
    }
    if name == array {
        assert(value_at(new, column_of(array)) == v);
        lemma_plain_field(g, query, after, new, name);
    } else if name == "_index"@ {
        assert(value_at(new, "_index"@) == place);
        lemma_plain_field(g, query, after, new, name);
    } else if name == "@id"@ {
        assert(value_at(new, "@id"@) == id);
        lemma_plain_field(g, query, after, new, name);
    } else {
        lemma_other_field(g, query, cols, row, new, array, v, place, id, name);
    }
}

/// The row of an event that is kept for want of a value has in every field but those
/// inside the array what the event had.
pub(in crate::cql) proof fn lemma_kept_row(
    g: Ground,
    query: Text,
    cols: Layout,
    row: Record,
    new: Record,
    array: Text,
    name: Text,
)
    requires
        splittable(cols, array),
        remade(
            row,
            new,
            array,
            value_at(row, column_of(array)),
            value_at(row, "_index"@),
            value_at(row, "@id"@),
        ),
        name.len() > 0,
        !inside(array, name),
        !cols.lists.contains("@id"@),
        forall|c: Text| !own(c) ==> flat(#[trigger] value_at(row, c)),
    ensures
        event_of(g, query, split_cols(cols, array), new)(name) == event_of(g, query, cols, row)(
            name,
        ),
{
    hide(goes);
    hide(inside);
    hide(field);
    let after = split_cols(cols, array);
    let value = value_at(row, column_of(array));
    let place = value_at(row, "_index"@);
    let id = value_at(row, "@id"@);
    lemma_set_names();
    lemma_columns_apart(array, array);
    assert(column_of(array) == array);
    assert(array != "@timestamp"@) by {
        reveal_strlit("@timestamp");
        assert("@timestamp"@[0] == '@');
    }
    assert(flat(value) && flat(place) && flat(id));
    lemma_remade_flat(row, new, array, value, place, id);
    if name == array || name == "_index"@ || name == "@id"@ {
        assert(value_at(new, column_of(name)) == value_at(row, column_of(name)));
        lemma_plain_field(g, query, cols, row, name);
        lemma_plain_field(g, query, after, new, name);
    } else {
        lemma_other_field(g, query, cols, row, new, array, value, place, id, name);
    }
}

/// Whether an event is the piece of the element of `x` at a place, as far as its
/// `_index` and the field of the array's name go.
spec fn is_piece_at(y: Event, x: Event, array: Text, j: nat) -> bool {
    y("_index"@) == Value::Int(j as int) && y(array) == x(within(array, j, Seq::empty()))
}

/// The two events of an array of two elements: one for each element, with its place.
proof fn lemma_two_pieces(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    after: Events,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
        stage(g, seq![x], after),
    ensures
        after.len() == 2,
        (is_piece_at(after[0], x, array, 0) && is_piece_at(after[1], x, array, 1)) || (is_piece_at(
            after[0],
            x,
            array,
            1,
        ) && is_piece_at(after[1], x, array, 0)),
{
    reveal_strlit("_index");
    let before = seq![x];
    let base = super::super::super::stages::arrays::split_fields_of(query, cols, array);
    let any = super::super::super::stages::arrays::in_any_order(base);
    let named = |name: Text| query_name(query, name);
    let made = choose|made: Events| #[trigger]
        any(g, before, made) && super::super::super::stages::named::agree_on(made, after, named);
    let (taken, pieces, given) = choose|taken: Seq<int>, pieces: Events, given: Seq<int>|
        {
            &&& #[trigger] opentide_semantics::env::is_order(taken, before.len())
            &&& base(g, reordered(before, taken), pieces)
            &&& #[trigger] opentide_semantics::env::is_order(given, pieces.len())
            &&& made == reordered(pieces, given)
        };
    let ordered = reordered(before, taken);
    assert(ordered =~= before);
    // Two elements are all that the event has: none is past those read.
    assert(!super::super::super::stages::arrays::split_longer(x, array)) by {
        assert(!has_element(x, array, 2));
    }
    assert(split(
        super::super::super::stages::read::columns::rows_asked(g),
        ordered,
        array,
        pieces,
    ));
    let count = choose|count: spec_fn(Event) -> nat|
        {
            &&& forall|i: int|
                0 <= i < ordered.len() ==> ends_at(ordered[i], array, #[trigger] count(ordered[i]))
            &&& #[trigger] each_or_none(ordered, pieces_of(array, count), pieces)
        };
    assert(ends_at(ordered[0], array, count(ordered[0])));
    let n = count(x);
    assert(n == 2) by {
        if n < 2 {
            assert(has_element(x, array, n));
        }
        if n > 2 {
            assert(has_element(x, array, 2));
        }
    }
    let of = pieces_of(array, count);
    let two = Seq::new(2, |k: int| piece(x, array, k as nat));
    assert(of(x) == Some(two));
    let kept = choose|kept: Seq<bool>|
        {
            &&& #[trigger] kept.len() == ordered.len()
            &&& pieces == Seq::new(
                ordered.len(),
                |i: int|
                    match of(ordered[i]) {
                        Some(made) => made,
                        None => if kept[i] {
                            seq![ordered[i]]
                        } else {
                            Seq::empty()
                        },
                    },
            ).flatten()
        };
    let parts = Seq::new(
        ordered.len(),
        |i: int|
            match of(ordered[i]) {
                Some(made) => made,
                None => if kept[i] {
                    seq![ordered[i]]
                } else {
                    Seq::empty()
                },
            },
    );
    assert(parts =~= seq![two]);
    seq![two].lemma_flatten_one_element();
    assert(pieces == two);
    assert forall|j: int| 0 <= j < 2 implies is_piece_at(#[trigger] two[j], x, array, j as nat) by {
        let p = piece(x, array, j as nat);
        assert(array.take(array.len() as int) =~= array);
        assert(array.skip(array.len() as int) =~= Seq::empty());
        assert(within(array, j as nat, Seq::empty()) =~= within(
            array,
            j as nat,
            array.skip(array.len() as int),
        ));
    }
    // The two are given in one order or the other.
    assert(given.len() == 2);
    assert(0 <= given[0] < 2 && 0 <= given[1] < 2);
    assert(given[0] != given[1]);
    assert forall|k: int| 0 <= k < 2 implies is_piece_at(
        #[trigger] after[k],
        x,
        array,
        given[k] as nat,
    ) by {
        assert(made[k] == two[given[k]]);
        assert(named("_index"@) && named(array));
        assert(made[k]("_index"@) == after[k]("_index"@));
        assert(made[k](array) == after[k](array));
        assert(is_piece_at(two[given[k]], x, array, given[k] as nat));
    }
    assert(is_piece_at(after[0], x, array, given[0] as nat));
    assert(is_piece_at(after[1], x, array, given[1] as nat));
}

/// An event with `[x, y]` cannot give one event.
proof fn lemma_split_not_one(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    one: Event,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
    ensures
        !stage(g, seq![x], seq![one]),
{
    if stage(g, seq![x], seq![one]) {
        lemma_two_pieces(query, cols, call, array, stage, g, x, seq![one]);
    }
}

/// Nor two events with the places of the elements swapped.
proof fn lemma_split_not_swapped(
    query: Text,
    cols: Layout,
    call: Call,
    array: Text,
    stage: Stage,
    g: Ground,
    x: Event,
    first: Event,
    second: Event,
)
    requires
        split_args(call) == Some(array),
        split_means(query, cols, call, stage),
        !cols.lists.contains(list_column(array)),
        array.len() > 0,
        array != "_index"@,
        array != "@id"@,
        query_name(query, array),
        query_name(query, "_index"@),
        ends_at(x, array, 2),
        there(x(within(array, 0, Seq::empty()))),
        there(x(within(array, 1, Seq::empty()))),
        x(within(array, 0, Seq::empty())) != x(within(array, 1, Seq::empty())),
        first(array) == x(within(array, 0, Seq::empty())),
        first("_index"@) == Value::Int(1),
    ensures
        !stage(g, seq![x], seq![first, second]),
{
    if stage(g, seq![x], seq![first, second]) {
        lemma_two_pieces(query, cols, call, array, stage, g, x, seq![first, second]);
    }
}

} // verus!
