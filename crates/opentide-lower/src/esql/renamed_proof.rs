//! What `RENAME` needs of the frame: which of the columns before it each name reads once
//! its clauses are done, that [`stages::renamed_by`](super::stages::renamed_by) says so,
//! and that the one `map` of the lowering does.
//!
//! The query's clauses go one after another, and the lowering moves every column at
//! once, so both are held against [`renamed_from`], the column a name comes from.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Rename;
use opentide_semantics::demand::lemma_place;
use opentide_semantics::env::Tuple;
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::lemma_with;
use opentide_semantics::module as means;
use opentide_semantics::nodes::names_it;
use opentide_semantics::value::{Record, Text, Value, one, over, own, value_at, with};
use vstd::prelude::*;

use super::columns_proof::{
    Moves, apart, cols_stand, each_meant, flat_row, known_to, lemma_doubled_one, lemma_flat_reads,
    lemma_gives_remade, lemma_moved_at, lemma_one_one, lemma_own_unmarked, lemma_same_keys,
    lemma_sort_own, lemma_stored_kinds, lemma_tidy_remade, lemma_unsorted_at, moved_row,
    named_turns, no_other, own_column, remakes, row_maker, row_moves, seen, standing, tidy,
    tidy_row,
};
use super::fits::{named_type, said_single, singles_hold};
use super::meaning::{Columns, read, stored};
use super::sorted_proof::{Turns, turned, unsorted};
use super::staged::{How, gives, then};
use super::stages::{
    Flow, Told, all_named, asked, clauses, known_as, moved_to, of_events, put, renamed_by,
    renamed_columns, renamed_once,
};
use super::value::doubled;

verus! {

/// The column of before that a name reads after these clauses: `None` for one that was
/// renamed away.
pub(super) open spec fn renamed_from(of: Seq<(Text, Text)>, name: Text) -> Option<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Some(name)
    } else {
        let (old, new) = of.last();
        let before = of.drop_last();
        if name == new {
            renamed_from(before, old)
        } else if name == old {
            None
        } else {
            renamed_from(before, name)
        }
    }
}

/// The names that the clauses of a `RENAME` set, and that no later one takes away.
pub(super) open spec fn now_names(of: Seq<(Text, Text)>) -> Set<Text>
    decreases of.len(),
{
    if of.len() == 0 {
        Set::empty()
    } else {
        now_names(of.drop_last()).remove(of.last().0).insert(of.last().1)
    }
}

/// Whether each clause renames a column that is still there: Elasticsearch refuses a
/// query that names one that an earlier clause renamed away ("Column [a] renamed to [b]
/// and is no longer available").
pub(super) open spec fn all_there(of: Seq<(Text, Text)>) -> bool {
    forall|i: int| 0 <= i < of.len() ==> renamed_from(#[trigger] of.take(i), of[i].0) is Some
}

/// The columns after these clauses.
pub(super) open spec fn cols_after(of: Seq<(Text, Text)>, cols: Columns) -> Columns
    decreases of.len(),
{
    if of.len() == 0 {
        cols
    } else {
        let before = cols_after(of.drop_last(), cols);
        let (old, new) = of.last();
        if old == new {
            before
        } else {
            renamed_columns(before, old, new)
        }
    }
}

/// A row after these clauses.
pub(super) open spec fn row_after(of: Seq<(Text, Text)>, cols: Columns, row: Record) -> Record
    decreases of.len(),
{
    if of.len() == 0 {
        row
    } else {
        let before = row_after(of.drop_last(), cols, row);
        let (old, new) = of.last();
        if old == new {
            before
        } else {
            moved_to(before, stored(cols_after(of.drop_last(), cols), old), doubled(new))
        }
    }
}

/// `RENAME`, as [`renamed_by`] says it.
pub(super) open spec fn rename_step(of: Seq<(Text, Text)>) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| after == renamed_by(of, before)
}

/// The clauses go over each row by itself.
proof fn lemma_renamed_rows(of: Seq<(Text, Text)>, flow: Flow)
    ensures
        renamed_by(of, flow) == (Flow {
            cols: cols_after(of, flow.cols),
            rows: each_meant(|row: Record| row_after(of, flow.cols, row), flow.rows),
            series: flow.series,
        }),
    decreases of.len(),
{
    let sem = |row: Record| row_after(of, flow.cols, row);
    if of.len() == 0 {
        assert(each_meant(sem, flow.rows) =~= flow.rows);
    } else {
        let rest = of.drop_last();
        lemma_renamed_rows(rest, flow);
        let (old, new) = of.last();
        let before = renamed_by(rest, flow);
        assert(renamed_once(before, old, new).rows =~= each_meant(sem, flow.rows));
    }
}

/// What a row has once a column is written or, by a null, taken away.
pub(super) proof fn lemma_put_at(row: Record, name: Text, v: Value, s: Text)
    ensures
        value_at(put(row, name, v), s) == if s == name {
            v
        } else {
            value_at(row, s)
        },
    decreases row.len(),
{
    if v is Missing {
        reveal(Seq::filter);
        let out = put(row, name, v);
        if row.len() > 0 {
            let rest = row.drop_last();
            let before = put(rest, name, v);
            lemma_put_at(rest, name, v, s);
            assert(out == if row.last().0 != name {
                before.push(row.last())
            } else {
                before
            });
            assert(before.push(row.last()).drop_last() =~= before);
            assert(out.len() > 0 && row.last().0 != name ==> out.last() == row.last());
            lemma_place(row, s);
            lemma_place(rest, s);
            lemma_place(before, s);
            lemma_place(out, s);
        }
    } else {
        lemma_with(row, name, v, s);
    }
}

/// Whether what a name reads after the clauses is what the column it comes from read
/// before them, and a name that comes from none reads nothing.
pub(super) open spec fn reads_from(
    from: Option<Text>,
    name: Text,
    cols: Columns,
    row: Record,
    after: Columns,
    made: Record,
) -> bool {
    &&& match from {
        Some(of) => {
            &&& named_type(after, name) == named_type(cols, of)
            &&& said_single(after, name) == said_single(cols, of)
            &&& value_at(made, stored(after, name)) == value_at(row, stored(cols, of))
        },
        None => {
            &&& !after.known.contains_key(name)
            &&& !(after.clock && name == "@timestamp"@)
            &&& value_at(made, doubled(name)) is Missing
        },
    }
    &&& stored(after, name) != doubled(name) ==> value_at(made, doubled(name)) is Missing
}

/// The columns stay apart when one is renamed.
proof fn lemma_renamed_apart(cols: Columns, old: Text, new: Text)
    requires
        apart(cols),
        old != new,
    ensures
        apart(renamed_columns(cols, old, new)),
        stored(renamed_columns(cols, old, new), new) == doubled(new),
        stored(renamed_columns(cols, old, new), old) == doubled(old),
        forall|name: Text|
            name != old && name != new ==> #[trigger] stored(renamed_columns(cols, old, new), name)
                == stored(cols, name),
{
    let after = renamed_columns(cols, old, new);
    assert forall|name: Text| name != old && name != new implies #[trigger] stored(after, name)
        == stored(cols, name) by {}
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        lemma_doubled_one(a, b);
        assert(a == old || a == new || stored(after, a) == stored(cols, a));
        assert(b == old || b == new || stored(after, b) == stored(cols, b));
    }
}

/// After the clauses, each name reads what [`renamed_from`] says.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_renamed_reads(of: Seq<(Text, Text)>, cols: Columns, row: Record)
    requires
        apart(cols),
        no_other(cols, row),
        all_there(of),
    ensures
        apart(cols_after(of, cols)),
        cols_after(of, cols).open == cols.open,
        cols_after(of, cols).ecs == cols.ecs,
        forall|name: Text| #[trigger]
            reads_from(
                renamed_from(of, name),
                name,
                cols,
                row,
                cols_after(of, cols),
                row_after(of, cols, row),
            ),
    decreases of.len(),
{
    let (after, made) = (cols_after(of, cols), row_after(of, cols, row));
    if of.len() == 0 {
        assert forall|name: Text| #[trigger]
            reads_from(renamed_from(of, name), name, cols, row, after, made) by {
            if stored(cols, name) != doubled(name) {
                assert(value_at(row, doubled(name)) is Missing);
            }
        }
    } else {
        let rest = of.drop_last();
        assert(all_there(rest)) by {
            assert forall|i: int| 0 <= i < rest.len() implies renamed_from(
                #[trigger] rest.take(i),
                rest[i].0,
            ) is Some by {
                assert(rest.take(i) =~= of.take(i));
                assert(rest[i] == of[i]);
            }
        }
        lemma_renamed_reads(rest, cols, row);
        let (old, new) = of.last();
        assert(of.take(of.len() - 1) =~= rest);
        assert(renamed_from(rest, old) is Some);
        let (mid, held) = (cols_after(rest, cols), row_after(rest, cols, row));
        assert(reads_from(renamed_from(rest, old), old, cols, row, mid, held));
        if old != new {
            lemma_renamed_apart(mid, old, new);
            let v = value_at(held, stored(mid, old));
            let first = put(held, stored(mid, old), Value::Missing);
            let second = put(first, doubled(new), Value::Missing);
            assert forall|name: Text| #[trigger]
                reads_from(renamed_from(of, name), name, cols, row, after, made) by {
                assert(reads_from(renamed_from(rest, name), name, cols, row, mid, held));
                lemma_stored_kinds(mid, name);
                lemma_stored_kinds(mid, old);
                lemma_stored_kinds(mid, new);
                lemma_doubled_one(name, old);
                lemma_doubled_one(name, new);
                lemma_doubled_one(old, new);
                assert forall|s: Text| #[trigger]
                    value_at(made, s) == if s == doubled(new) {
                        v
                    } else if s == stored(mid, old) {
                        Value::Missing
                    } else {
                        value_at(held, s)
                    } by {
                    lemma_put_at(held, stored(mid, old), Value::Missing, s);
                    lemma_put_at(first, doubled(new), Value::Missing, s);
                    lemma_put_at(second, doubled(new), v, s);
                }
                assert(stored(mid, name) == stored(mid, old) ==> name == old);
                assert(stored(after, name) == if name == old || name == new {
                    doubled(name)
                } else {
                    stored(mid, name)
                });
                assert(known_as(mid, old).ty == named_type(mid, old));
                assert(known_as(mid, old).single == said_single(mid, old));
            }
        } else {
            assert forall|name: Text| #[trigger]
                reads_from(renamed_from(of, name), name, cols, row, after, made) by {
                assert(reads_from(renamed_from(rest, name), name, cols, row, mid, held));
            }
        }
    }
}

/// What the `map` of a `RENAME` has to say: each name that a clause gave is set to the
/// column it comes from, one that was renamed away goes, and the others stay.
pub(super) open spec fn renames_say(
    of: Seq<(Text, Text)>,
    cols: Columns,
    set: Moves,
    drop: means::Naming,
    after: Columns,
) -> bool {
    &&& after.open == cols.open
    &&& after.ecs == cols.ecs
    &&& forall|k: int| 0 <= k < set.len() ==> is_renamed(of, cols, #[trigger] set[k])
    &&& forall|name: Text| #[trigger] goes_or_stays(of, cols, set, drop, after, name)
    &&& forall|s: Text| #[trigger] own(s) ==> !names_it(drop, s)
}

/// Whether a column is set to where the name it comes from is stored.
pub(super) open spec fn is_renamed(
    of: Seq<(Text, Text)>,
    cols: Columns,
    one: (Text, Text),
) -> bool {
    exists|name: Text|
        one.0 == #[trigger] doubled(name) && renamed_from(of, name) is Some && one.1 == stored(
            cols,
            renamed_from(of, name)->0,
        )
}

/// What is said of one name.
pub(super) open spec fn goes_or_stays(
    of: Seq<(Text, Text)>,
    cols: Columns,
    set: Moves,
    drop: means::Naming,
    after: Columns,
    name: Text,
) -> bool {
    match renamed_from(of, name) {
        None => {
            &&& names_it(drop, doubled(name))
            &&& !after.known.contains_key(name)
            &&& !(after.clock && name == "@timestamp"@)
        },
        Some(from) => {
            ||| after.known.contains_key(name) && after.known[name] == (super::meaning::Column {
                stored: doubled(name),
                ..own_column(cols, from)
            }) && set.contains((doubled(name), stored(cols, from)))
            ||| {
                &&& from == name
                &&& !now_names(of).contains(name)
                &&& !names_it(drop, doubled(name))
                &&& after.known.contains_key(name) == cols.known.contains_key(name)
                &&& cols.known.contains_key(name) ==> after.known[name] == cols.known[name]
                &&& name == "@timestamp"@ ==> after.clock == cols.clock
                &&& forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0 != doubled(name)
            }
        },
    }
}

/// A `RENAME` gives no column but those that were there and those that it names.
proof fn lemma_renamed_known(of: Seq<(Text, Text)>, cols: Columns, name: Text)
    ensures
        cols_after(of, cols).known.contains_key(name) ==> now_names(of).contains(name)
            || cols.known.contains_key(name),
        cols_after(of, cols).clock ==> cols.clock,
    decreases of.len(),
{
    if of.len() > 0 {
        lemma_renamed_known(of.drop_last(), cols, name);
    }
}

/// The columns that the lowering has after a `RENAME` are apart, and say of each name
/// what the query's do.
#[verifier::spinoff_prover]
proof fn lemma_renamed_stand(
    of: Seq<(Text, Text)>,
    cols: Columns,
    set: Moves,
    drop: means::Naming,
    after: Columns,
)
    requires
        apart(cols),
        all_there(of),
        renames_say(of, cols, set, drop, after),
    ensures
        cols_stand(cols_after(of, cols), after),
        apart(after),
{
    let meant = cols_after(of, cols);
    let row: Record = Seq::empty();
    assert(no_other(cols, row));
    lemma_renamed_reads(of, cols, row);
    assert forall|name: Text| #[trigger] known_to(after, name) implies named_type(meant, name)
        == named_type(after, name) && said_single(meant, name) == said_single(after, name) by {
        assert(goes_or_stays(of, cols, set, drop, after, name));
        assert(reads_from(
            renamed_from(of, name),
            name,
            cols,
            row,
            meant,
            row_after(of, cols, row),
        ));
    }
    assert forall|name: Text| #[trigger] known_to(meant, name) implies known_to(after, name) by {
        assert(goes_or_stays(of, cols, set, drop, after, name));
        lemma_renamed_known(of, cols, name);
        assert(reads_from(
            renamed_from(of, name),
            name,
            cols,
            row,
            meant,
            row_after(of, cols, row),
        ));
    }
    assert forall|name: Text| #[trigger]
        after.known.contains_key(name) implies after.known[name].stored == doubled(name)
        || after.known[name].stored == stored(cols, name) by {
        assert(goes_or_stays(of, cols, set, drop, after, name));
    }
    assert forall|name: Text| after.known.contains_key(name) implies (
    #[trigger] after.known[name]).stored == doubled(name) || own(after.known[name].stored)
        && !super::sorted_proof::is_own(after.known[name].stored) by {
        assert(after.known.contains_key(name));
        lemma_stored_kinds(cols, name);
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        assert(goes_or_stays(of, cols, set, drop, after, a));
        assert(goes_or_stays(of, cols, set, drop, after, b));
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        lemma_doubled_one(a, b);
        assert(stored(after, a) == doubled(a) || stored(after, a) == stored(cols, a));
        assert(stored(after, b) == doubled(b) || stored(after, b) == stored(cols, b));
    }
}

/// What a row of the `map` has of each name.
#[verifier::spinoff_prover]
proof fn lemma_rename_at(
    of: Seq<(Text, Text)>,
    cols: Columns,
    set: Moves,
    drop: means::Naming,
    after: Columns,
    row: Record,
    name: Text,
)
    requires
        apart(cols),
        renames_say(of, cols, set, drop, after),
        tidy_row(cols, row),
    ensures
        ({
            let made = moved_row(set, None, drop, row);
            match renamed_from(of, name) {
                Some(from) => {
                    &&& one(value_at(made, stored(after, name))) == one(
                        value_at(row, stored(cols, from)),
                    )
                    &&& stored(after, name) != doubled(name) ==> value_at(
                        made,
                        doubled(name),
                    ) is Missing
                    &&& !known_to(after, name) ==> value_at(made, doubled(name)) is Missing
                },
                None => stored(after, name) == doubled(name) && value_at(
                    made,
                    doubled(name),
                ) is Missing,
            }
        }),
{
    let made = moved_row(set, None, drop, row);
    let s = doubled(name);
    assert(goes_or_stays(of, cols, set, drop, after, name));
    lemma_stored_kinds(cols, name);
    lemma_moved_at(set, None, drop, row, s);
    lemma_moved_at(set, None, drop, row, stored(cols, name));
    assert forall|k: int| 0 <= k < set.len() implies !own((#[trigger] set[k]).0) && (set[k].0 == s
        ==> renamed_from(of, name) is Some && set[k].1 == stored(
        cols,
        renamed_from(of, name)->0,
    )) by {
        assert(is_renamed(of, cols, set[k]));
        let other = choose|other: Text|
            set[k].0 == #[trigger] doubled(other) && renamed_from(of, other) is Some && set[k].1
                == stored(cols, renamed_from(of, other)->0);
        lemma_doubled_one(name, other);
        lemma_sort_own(doubled(other));
    }
    if let Some(from) = renamed_from(of, name) {
        if set.contains((s, stored(cols, from))) && after.known.contains_key(name)
            && after.known[name].stored == s {
            let k = set.index_of((s, stored(cols, from)));
            assert(set[k].0 == s);
            lemma_one_one(value_at(row, stored(cols, from)));
        }
    }
}

/// A row of a `RENAME`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_rename_row(
    t: Told,
    by: Turns,
    of: Seq<(Text, Text)>,
    cols: Columns,
    set: Moves,
    drop: means::Naming,
    after: Columns,
    row: Record,
)
    requires
        apart(cols),
        named_turns(by),
        all_there(of),
        renames_say(of, cols, set, drop, after),
    ensures
        row_moves(
            t,
            by,
            cols,
            cols_after(of, cols),
            after,
            |row: Record| row_after(of, cols, row),
            row_maker(set, None, drop),
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(after, moved_row(set, None, drop, row)),
{
    if tidy_row(cols, row) {
        let meant = cols_after(of, cols);
        let made = moved_row(set, None, drop, row);
        lemma_moved_at(set, None, drop, row, Seq::empty());
        assert forall|k: int| 0 <= k < by.len() implies value_at(made, (#[trigger] by[k]).0)
            == value_at(row, by[k].0) by {
            let s = by[k].0;
            lemma_sort_own(s);
            lemma_moved_at(set, None, drop, row, s);
            assert(!names_it(drop, s));
            assert forall|m: int| 0 <= m < set.len() implies (#[trigger] set[m]).0 != s by {
                assert(is_renamed(of, cols, set[m]));
            }
        }
        assert forall|s: Text| #[trigger] own(s) implies value_at(made, s) == value_at(row, s) by {
            lemma_moved_at(set, None, drop, row, s);
            assert(!names_it(drop, s));
            assert forall|m: int| 0 <= m < set.len() implies (#[trigger] set[m]).0 != s by {
                assert(is_renamed(of, cols, set[m]));
            }
        }
        lemma_own_unmarked(row, made);
        lemma_same_keys(by, made, row);
        let plain = unsorted(row);
        assert(no_other(cols, plain)) by {
            assert forall|name: Text|
                !known_to(cols, name) || stored(cols, name) != doubled(name) implies value_at(
                plain,
                #[trigger] doubled(name),
            ) is Missing by {
                lemma_sort_own(doubled(name));
                lemma_unsorted_at(row, doubled(name));
            }
        }
        lemma_renamed_reads(of, cols, plain);
        lemma_renamed_stand(of, cols, set, drop, after);
        let said = row_after(of, cols, plain);
        let own_row = unsorted(made);
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(meant, said, name) == seen(after, own_row, name)
                || !known_to(after, name) && value_at(own_row, doubled(name)) is Missing by {
            lemma_rename_at(of, cols, set, drop, after, row, name);
            assert(reads_from(renamed_from(of, name), name, cols, plain, meant, said));
            lemma_stored_kinds(after, name);
            lemma_unsorted_at(made, stored(after, name));
            lemma_unsorted_at(made, doubled(name));
            if let Some(from) = renamed_from(of, name) {
                lemma_stored_kinds(cols, from);
                lemma_unsorted_at(row, stored(cols, from));
            }
        }
        assert forall|name: Text|
            !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
            made,
            #[trigger] doubled(name),
        ) is Missing by {
            lemma_rename_at(of, cols, set, drop, after, row, name);
        }
        if singles_hold(asked(t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(t, after, made),
                name,
            ) is List) by {
                assert(goes_or_stays(of, cols, set, drop, after, name));
                lemma_rename_at(of, cols, set, drop, after, row, name);
                let from = renamed_from(of, name)->0;
                assert(said_single(cols, from));
                assert(!(read(asked(t, cols, row), from) is List));
                lemma_flat_reads(made, stored(after, name));
                lemma_flat_reads(row, stored(cols, from));
            }
        }
    }
}

/// `RENAME`, of a `map` that moves its columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_rename(
    input: Json,
    node: Json,
    of: Seq<(Text, Text)>,
    set: Moves,
    drop: means::Naming,
    h: How,
    cols: Columns,
    after: Columns,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        named_turns(by),
        all_there(of),
        renames_say(of, cols, set, drop, after),
        remakes(input, node, h, row_maker(set, None, drop)),
    ensures
        gives(node, h, after, series, turned(by, then(may, standing(rename_step(of))))),
        tidy(node, h, after),
{
    let made = row_maker(set, None, drop);
    let meant = cols_after(of, cols);
    let sem = |row: Record| row_after(of, cols, row);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    lemma_renamed_stand(of, cols, set, drop, after);
    assert forall|row: Record| #[trigger]
        row_moves(h.t, by, cols, meant, after, sem, made, row) by {
        lemma_rename_row(h.t, by, of, cols, set, drop, after, row);
    }
    assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
        after,
        made(row),
    ) by {
        lemma_rename_row(h.t, by, of, cols, set, drop, after, row);
    }
    assert forall|rows: opentide_semantics::env::Table| #[trigger]
        rename_step(of)(
            Flow { cols, rows, series },
            Flow { cols: meant, rows: each_meant(sem, rows), series },
        ) by {
        lemma_renamed_rows(of, Flow { cols, rows, series });
    }
    lemma_gives_remade(
        input,
        node,
        made,
        h,
        cols,
        meant,
        after,
        series,
        by,
        sem,
        rename_step(of),
        may,
    );
    lemma_tidy_remade(input, node, made, h, cols, after);
}

} // verus!
