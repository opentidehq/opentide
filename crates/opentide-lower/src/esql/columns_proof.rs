//! What `KEEP`, `DROP` and `RENAME` need of the frame: how a pattern reads a name, what
//! a `map` that names the columns that stay makes of a row, and what it is for a table
//! of the module to stand for one of the query.
//!
//! The lowering stores a column under its own name once a command has named it, where
//! [`stages`](super::stages) leaves it where it was (`$time`, `$id`). So a command is
//! proved up to [`stands_for`]: each column that the query has there reads the same, of
//! the same type, and a column it has not reads as nothing.
//!
//! Only ghost code: a normal build has none of it.
use opentide_esql::reading::Pattern;
use opentide_semantics::canonical::get;
use opentide_semantics::demand::lemma_place;
use opentide_semantics::env::{Scope, Table, Tuple};
use opentide_semantics::form;
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::{lemma_left, lemma_over};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{fits_name, names_it, staying};
use opentide_semantics::value::{
    Record, Text, Value, below, column, columns, gathered, holds, listed, one, over, own, place,
    value_at, with,
};
use vstd::prelude::*;

use super::chained_proof::lemma_with_at;
use super::fits::{named_type, said_single, singles_hold};
use super::meaning::{Columns, read, stored};
use super::sorted_proof::{
    Turns, allowed, in_turn, is_own, sort_column, turn_values, turned, unsorted, ways,
};
use super::staged::{How, gives, gives_so, is_read, singles, then};
use super::stages::{
    Flow, Told, asked, fits_pieces, matched_by, of_events, piece_texts, project_command, projected,
    projected_columns, taken_column,
};
use super::value::doubled;
use crate::form::{Term, Value as _};
use crate::made::nodes::{lemma_map_says, map_says};
use crate::made::{each, each_pair, pair, says_plan, says_term};
use crate::told::rows::{is_sorted, lemma_map_on, set_on};
use crate::told::{gives as term_gives, lemma_plain_gives};

verus! {

// Tables that stand for others ------------------------------------------------------
/// Whether a query has a column of a name here, as far as its text says.
pub(super) open spec fn known_to(cols: Columns, name: Text) -> bool {
    cols.open || cols.known.contains_key(name) || cols.clock && name == "@timestamp"@
}

/// Whether `b` has the columns of `a`, and those that it has are as `a` knows them.
pub(super) open spec fn cols_stand(a: Columns, b: Columns) -> bool {
    &&& forall|name: Text| #[trigger]
        known_to(b, name) ==> named_type(a, name) == named_type(b, name) && said_single(a, name)
            == said_single(b, name)
    &&& forall|name: Text| #[trigger] known_to(a, name) ==> known_to(b, name)
}

/// What a row has of a column.
pub(super) open spec fn seen(cols: Columns, row: Record, name: Text) -> Value {
    one(value_at(row, stored(cols, name)))
}

/// Whether a row reads as another: each column that `b` has, and none that it has not.
pub(super) open spec fn row_stands(a: Columns, row: Record, b: Columns, own_row: Record) -> bool {
    forall|name: Text| #[trigger]
        known_to(b, name) && seen(a, row, name) == seen(b, own_row, name) || !known_to(b, name)
            && value_at(own_row, doubled(name)) is Missing
}

/// Whether the table `b` stands for the table `a`: the same rows in the same order,
/// behind the same events, whose columns read the same.
pub(super) open spec fn stands_for(a: Flow, b: Flow) -> bool {
    &&& cols_stand(a.cols, b.cols)
    &&& a.series == b.series
    &&& a.rows.len() == b.rows.len()
    &&& forall|i: int|
        0 <= i < a.rows.len() ==> (#[trigger] a.rows[i]).behind == b.rows[i].behind && row_stands(
            a.cols,
            a.rows[i].row,
            b.cols,
            b.rows[i].row,
        )
}

/// A command up to what stands for what it gives.
pub(super) open spec fn standing(step: spec_fn(Flow, Flow) -> bool) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|meant: Flow| #[trigger] step(before, meant) && stands_for(meant, after)
}

/// `KEEP` or `DROP`, as [`project_command`] says it.
pub(super) open spec fn project_step(of: Seq<Pattern>, keep: bool) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| project_command(piece_texts(of), keep, before, after)
}

// What the rows of a query are ------------------------------------------------------
/// Whether a value is one that a column of Elasticsearch holds: no map, and no list of
/// lists or of maps.
pub(super) open spec fn flat(v: Value) -> bool {
    match v {
        Value::Map(_) => false,
        Value::List(items) => forall|i: int|
            0 <= i < items.len() ==> !((#[trigger] items[i]) is Map || items[i] is List),
        _ => true,
    }
}

/// Whether each column of a row is so.
pub(super) open spec fn flat_row(row: Record) -> bool {
    forall|i: int| 0 <= i < row.len() ==> flat((#[trigger] row[i]).1)
}

/// Whether the names of the columns are apart: each is stored under its own name or in
/// one of the module's own columns, and no two in one. A `FORK` or a `FROM` of several
/// that stores one column under two names is not told of here.
pub(super) open spec fn apart(cols: Columns) -> bool {
    &&& forall|name: Text|
        cols.known.contains_key(name) ==> (#[trigger] cols.known[name]).stored == doubled(name)
            || own(cols.known[name].stored) && !is_own(cols.known[name].stored)
    &&& forall|a: Text, b: Text| #[trigger] stored(cols, a) == #[trigger] stored(cols, b) ==> a == b
}

/// Whether a row has only columns that the query has: none under the name of a column
/// that is stored elsewhere (`@timestamp` while the event's time is `$time`), and none
/// that the query has not, where it knows them all.
pub(super) open spec fn no_other(cols: Columns, row: Record) -> bool {
    forall|name: Text|
        !known_to(cols, name) || stored(cols, name) != doubled(name) ==> value_at(
            row,
            #[trigger] doubled(name),
        ) is Missing
}

/// What is asked of the rows that a plan gives, wherever it is read: what Elasticsearch's
/// tables are. It is a premise on the plan. `KEEP`, `DROP`, `RENAME`, `WHERE` and `EVAL` are
/// proved to keep it (`chained_proof`), and what a `STATS` gives has it whatever came before
/// (`stats_proof::tidied`).
#[verifier::opaque]
pub(super) open spec fn tidy(j: Json, h: How, cols: Columns) -> bool {
    &&& apart(cols)
    &&& forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> tidy_row(cols, (#[trigger] rows[i]).row))
}

/// The same of one row.
pub(super) open spec fn tidy_row(cols: Columns, row: Record) -> bool {
    flat_row(row) && no_other(cols, row) && unmarked(row)
}

/// Whether a column is one that a join or the aggregates of an `INLINE STATS` put beside the
/// query's for a while.
pub(super) open spec fn marked(c: Text) -> bool {
    "$lookup."@.is_prefix_of(c) || "$agg."@.is_prefix_of(c)
}

/// Whether a row has no column of a join's or of an aggregate's: each command drops its own when
/// it is done.
pub(super) open spec fn unmarked(row: Record) -> bool {
    forall|c: Text| marked(c) ==> #[trigger] value_at(row, c) is Missing
}

/// No name of a column of the query's, and none of a sort's or the event's, is under a mark.
pub(super) proof fn lemma_unmarked_names()
    ensures
        forall|x: Text| !marked(#[trigger] doubled(x)),
        forall|s: Text| #[trigger] sort_column(s) ==> !marked(s),
{
    letters!["$sort."];
    assert forall|x: Text| !marked(#[trigger] doubled(x)) by {
        lemma_mark_begins(doubled(x));
    }
    assert forall|s: Text| #[trigger] sort_column(s) implies !marked(s) by {
        lemma_mark_begins(s);
        assert(s.subrange(0, "$sort."@.len() as int) == "$sort."@);
        assert(s[1] == "$sort."@[1]);
    }
}

/// A row whose own columns are those of an unmarked row is unmarked.
pub(super) proof fn lemma_own_unmarked(row: Record, made: Record)
    requires
        unmarked(row),
        forall|s: Text| #[trigger] own(s) ==> value_at(made, s) == value_at(row, s),
    ensures
        unmarked(made),
{
    assert forall|c: Text| marked(c) implies #[trigger] value_at(made, c) is Missing by {
        lemma_mark_begins(c);
        assert(own(c));
    }
}

/// How a name under a mark begins.
pub(super) proof fn lemma_mark_begins(name: Text)
    ensures
        marked(name) ==> name.len() > 2 && name[0] == '$' && (name[1] == 'l' || name[1] == 'a'
            && name[2] == 'g'),
{
    letters!["$lookup." "$agg."];
    let (m, n) = ("$lookup."@, "$agg."@);
    if m.is_prefix_of(name) {
        assert(name.subrange(0, m.len() as int) == m);
        assert(name[0] == m[0] && name[1] == m[1]);
    }
    if n.is_prefix_of(name) {
        assert(name.subrange(0, n.len() as int) == n);
        assert(name[0] == n[0] && name[1] == n[1] && name[2] == n[2]);
    }
}

/// A row with no column named under a mark is unmarked.
pub(super) proof fn lemma_unnamed_unmarked(row: Record)
    requires
        forall|i: int| 0 <= i < row.len() ==> !marked((#[trigger] row[i]).0),
    ensures
        unmarked(row),
{
    assert forall|c: Text| marked(c) implies #[trigger] value_at(row, c) is Missing by {
        lemma_place_named(row, c);
    }
}

/// Setting a column that is under no mark keeps a row unmarked.
pub(super) proof fn lemma_with_unmarked(row: Record, name: Text, v: Value)
    requires
        unmarked(row),
        !marked(name),
    ensures
        unmarked(opentide_semantics::value::with(row, name, v)),
{
    assert forall|c: Text| marked(c) implies #[trigger] value_at(
        opentide_semantics::value::with(row, name, v),
        c,
    ) is Missing by {
        lemma_with_at(row, name, v, c);
    }
}

/// Whether the columns a sort put its keys in are named as it names them.
pub(super) open spec fn named_turns(by: Turns) -> bool {
    forall|k: int| 0 <= k < by.len() ==> sort_column((#[trigger] by[k]).0)
}

/// A column of a sort or of an aggregate is the module's own.
pub(super) proof fn lemma_sort_own(s: Text)
    ensures
        sort_column(s) ==> own(s),
        is_own(s) ==> own(s),
        forall|name: Text| #[trigger] doubled(name) == s ==> !own(s) && !sort_column(s),
{
    letters!["$sort." "$agg."];
    if "$agg."@.is_prefix_of(s) {
        assert(s[0] == "$agg."@[0] && s[1] == "$agg."@[1]);
    }
    if sort_column(s) {
        assert(s[0] == "$sort."@[0] && s[1] == "$sort."@[1]);
    }
}

/// A doubled name is of one name.
pub(super) proof fn lemma_doubled_one(a: Text, b: Text)
    ensures
        doubled(a) == doubled(b) ==> a == b,
{
    if doubled(a) == doubled(b) {
        let (x, y) = (doubled(a), doubled(b));
        if a.len() > 0 && a[0] == '$' {
            assert(x[0] == '$');
            assert(b.len() > 0 && b[0] == '$') by {
                if !(b.len() > 0 && b[0] == '$') {
                    assert(y == b);
                    assert(b[0] == '$');
                }
            }
            assert(a =~= x.skip(1));
            assert(b =~= y.skip(1));
        } else if b.len() > 0 && b[0] == '$' {
            assert(x == a);
            assert(a[0] == '$');
        }
    }
}

/// One value of one value is it.
pub(super) proof fn lemma_one_one(v: Value)
    ensures
        one(one(v)) == one(v),
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_one_one(items[0]);
        }
    }
}

/// One value of a value that a column holds is one that a column holds.
pub(super) proof fn lemma_one_flat(v: Value)
    requires
        flat(v),
    ensures
        flat(one(v)),
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is Map || items[0] is List));
            assert(one(v) == one(items[0]));
        }
    }
}

/// Of a value that no map is in there is nothing under a name.
proof fn lemma_nothing_under(v: Value, name: Text)
    requires
        flat(v),
    ensures
        column(v, name) is Missing,
{
    reveal(column);
    if let Value::List(items) = v {
        let found = columns(items, name);
        assert forall|i: int| 0 <= i < found.len() implies #[trigger] found[i] is Missing by {
            assert(!(items[i] is Map || items[i] is List));
            assert(found[i] == column(items[i], name));
        }
        let lists = found.map_values(|v: Value| listed(v));
        let there = |v: Value| !(v is Missing);
        crate::told::many::lemma_flattened(lists, there);
        assert forall|i: int, j: int|
            0 <= i < lists.len() && 0 <= j < lists[i].len() implies !there(
            #[trigger] lists[i][j],
        ) by {
            assert(found[i] is Missing);
            assert(lists[i] == seq![Value::Missing]);
        }
        let all = lists.flatten();
        assert forall|i: int| 0 <= i < all.len() implies !there(#[trigger] all[i]) by {
            if there(all[i]) {
                assert(exists|i: int| 0 <= i < all.len() && there(#[trigger] all[i]));
            }
        }
        lemma_filter_none(all, there);
        assert(gathered(found) is Missing);
    }
}

/// A filter that no element meets keeps none.
proof fn lemma_filter_none(of: Seq<Value>, f: spec_fn(Value) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> !f(#[trigger] of[i]),
    ensures
        of.filter(f).len() == 0,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies !f(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_filter_none(rest, f);
        assert(!f(of[of.len() - 1]));
    }
}

/// Whether each column of a row is flat but for those of the aggregates beside it.
pub(super) open spec fn flat_beside(row: Record) -> bool {
    forall|i: int|
        0 <= i < row.len() ==> flat((#[trigger] row[i]).1) || "$agg."@.is_prefix_of(row[i].0)
}

/// One more aggregate beside a row leaves the others as they were.
proof fn lemma_with_beside(r: Record, name: Text, v: Value)
    requires
        flat_beside(r),
        "$agg."@.is_prefix_of(name),
    ensures
        flat_beside(with(r, name, v)),
    decreases r.len(),
{
    if r.len() > 0 {
        let less = r.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies flat((#[trigger] less[i]).1)
            || "$agg."@.is_prefix_of(less[i].0) by {
            assert(less[i] == r[i]);
        }
        assert(flat(r[r.len() - 1].1) || "$agg."@.is_prefix_of(r[r.len() - 1].0));
        lemma_with_beside(less, name, v);
    }
}

/// A flat row with aggregates beside it.
pub(super) proof fn lemma_over_beside(row: Record, added: Record)
    requires
        flat_row(row),
        forall|i: int| 0 <= i < added.len() ==> "$agg."@.is_prefix_of((#[trigger] added[i]).0),
    ensures
        flat_beside(over(row, added)),
    decreases added.len(),
{
    if added.len() > 0 {
        let less = added.drop_last();
        assert forall|i: int| 0 <= i < less.len() implies "$agg."@.is_prefix_of(
            (#[trigger] less[i]).0,
        ) by {
            assert(less[i] == added[i]);
        }
        lemma_over_beside(row, less);
        assert("$agg."@.is_prefix_of(added[added.len() - 1].0));
        lemma_with_beside(over(row, less), added.last().0, added.last().1);
    }
}

/// Such a row reads the name of no aggregate from the column of that name.
pub(super) proof fn lemma_beside_reads(row: Record, name: Text)
    requires
        flat_beside(row),
        !"$agg."@.is_prefix_of(name),
    ensures
        column(Value::Map(row), name) == value_at(row, name),
{
    reveal(column);
    lemma_place(row, name);
    if !holds(row, name) {
        lemma_below_flat(row, name, name.len());
    }
}

/// Below the names of a flat row there is nothing.
proof fn lemma_below_flat(row: Record, name: Text, most: nat)
    requires
        flat_row(row) || flat_beside(row) && !"$agg."@.is_prefix_of(name),
    ensures
        below(Value::Map(row), name, most) is Missing,
    decreases most,
{
    reveal(column);
    if !(most <= 1 || most > name.len()) {
        let at = most - 1;
        let i = place(row, name.take(at));
        if name[at] == '.' && 0 <= i < row.len() {
            lemma_place_named(row, name.take(at));
            assert(flat(row[i].1)) by {
                if !flat_row(row) && "$agg."@.is_prefix_of(row[i].0) {
                    let n = "$agg."@.len() as int;
                    assert(row[i].0 == name.take(at) && n <= at);
                    assert(name.take(at).subrange(0, n) =~= name.subrange(0, n));
                    assert("$agg."@.is_prefix_of(name));
                }
            }
            lemma_nothing_under(row[i].1, name.skip(at + 1));
            assert(below(Value::Map(row), name, most) == column(row[i].1, name.skip(at + 1)));
        } else {
            lemma_below_flat(row, name, at as nat);
        }
    }
}

/// A flat row reads a name from the column of that name.
pub(super) proof fn lemma_flat_reads(row: Record, name: Text)
    requires
        flat_row(row),
    ensures
        column(Value::Map(row), name) == value_at(row, name),
        flat(value_at(row, name)),
{
    reveal(column);
    lemma_place(row, name);
    if !holds(row, name) {
        lemma_below_flat(row, name, name.len());
    } else {
        assert(flat(row[place(row, name)].1));
    }
}

/// What a filter by the names of a row leaves.
pub(super) proof fn lemma_filter_names(row: Record, f: spec_fn((Text, Value)) -> bool)
    requires
        flat_row(row),
    ensures
        flat_row(row.filter(f)),
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        assert(flat(row[row.len() - 1].1));
        assert forall|i: int| 0 <= i < row.drop_last().len() implies flat(
            (#[trigger] row.drop_last()[i]).1,
        ) by {
            assert(row.drop_last()[i] == row[i]);
        }
        lemma_filter_names(row.drop_last(), f);
    }
}

/// A row with a flat column more is flat.
pub(super) proof fn lemma_with_flat(row: Record, name: Text, v: Value)
    requires
        flat_row(row),
        flat(v),
    ensures
        flat_row(opentide_semantics::value::with(row, name, v)),
    decreases row.len(),
{
    if row.len() > 0 {
        let rest = row.drop_last();
        assert(flat(row[row.len() - 1].1));
        assert forall|i: int| 0 <= i < rest.len() implies flat((#[trigger] rest[i]).1) by {
            assert(rest[i] == row[i]);
        }
        lemma_with_flat(rest, name, v);
    }
}

/// A row with flat columns more is flat.
pub(super) proof fn lemma_over_flat(row: Record, set: Record)
    requires
        flat_row(row),
        flat_row(set),
    ensures
        flat_row(over(row, set)),
    decreases set.len(),
{
    if set.len() > 0 {
        let rest = set.drop_last();
        assert(flat(set[set.len() - 1].1));
        assert forall|i: int| 0 <= i < rest.len() implies flat((#[trigger] rest[i]).1) by {
            assert(rest[i] == set[i]);
        }
        lemma_over_flat(row, rest);
        lemma_with_flat(over(row, rest), set.last().0, set.last().1);
    }
}

// A `map` that moves columns --------------------------------------------------------
/// Columns set to others: the name of each and the one it is read from.
pub(super) type Moves = Seq<(Text, Text)>;

/// What a `map` makes of a row that sets columns to others of the row, and names those
/// that stay.
pub(super) open spec fn moved_row(
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
    row: Record,
) -> Record {
    over(staying(row, keep, drop), moved_columns(set, row))
}

/// The columns it sets.
pub(super) open spec fn moved_columns(set: Moves, row: Record) -> Record {
    Seq::new(set.len(), |k: int| (set[k].0, one(column(Value::Map(row), set[k].1))))
}

/// The names that nothing is named by.
pub(super) open spec fn no_names() -> means::Naming {
    means::Naming { names: Seq::empty(), like: Seq::empty() }
}

/// The names of a list of a draft.
pub(super) open spec fn texts_in(of: Seq<String>) -> Seq<Text> {
    of.map_values(|n: String| n@)
}

/// Whether a plan is a `map` of what `input` says that moves these columns.
pub(super) open spec fn map_read(
    p: means::Plan,
    input: Json,
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
) -> bool {
    match p {
        means::Plan::Map { input: q, set: made, keep: stay, drop: go } => {
            &&& says_plan(input, *q)
            &&& made.len() == set.len()
            &&& forall|i: int|
                0 <= i < set.len() ==> (#[trigger] made[i]).0 == set[i].0 && made[i].1
                    == means::Term::Field(set[i].1, None)
            &&& stay == keep
            &&& go == drop
        },
        _ => false,
    }
}

/// Whether a list of a draft sets these columns to others.
pub(super) open spec fn sets_say(of: Seq<(String, Term)>, set: Moves) -> bool {
    &&& of.len() == set.len()
    &&& forall|i: int|
        #![trigger of[i]]
        0 <= i < set.len() ==> of[i].0@ == set[i].0 && forall|x: means::Term| #[trigger]
            says_term(of[i].1.formal(), x) ==> x == means::Term::Field(set[i].1, None)
}

/// What stands under the names of a `map` that names columns: nothing where there are
/// none to name.
pub(super) open spec fn names_member(j: Json, key: Text, of: Seq<String>) -> bool {
    get(j, key) == Some(each(of)) || of.len() == 0 && get(j, key) is None
}

/// The names in a list of texts, where all are names: an empty text is none.
pub(super) proof fn lemma_texts_in(of: Seq<String>)
    ensures
        form::names(each(of)) is Some ==> form::names(each(of)) == Some(texts_in(of)),
{
    let all = each(of)->List_0;
    if form::names(each(of)) is Some {
        assert forall|i: int| 0 <= i < of.len() implies #[trigger] (form::names(each(of))->0)[i]
            == of[i]@ by {
            assert(all[i] == of[i].formal());
            assert(form::a_name(all[i]) is Some);
        }
        assert(form::names(each(of))->0 =~= texts_in(of));
    }
}

/// A `map` is read as what stands under its names.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_map_read(
    j: Json,
    input: Json,
    of: Seq<(String, Term)>,
    set: Moves,
    keep: Option<(Seq<String>, Seq<String>)>,
    drop: (Seq<String>, Seq<String>),
    p: means::Plan,
)
    requires
        says_plan(j, p),
        get(j, "node"@) == Some(Json::Str("map"@)),
        get(j, "input"@) == Some(input),
        get(j, "set"@) == Some(each_pair(of)),
        sets_say(of, set),
        match keep {
            Some((names, like)) => get(j, "keep"@) == Some(each(names)) && names_member(
                j,
                "keep_like"@,
                like,
            ),
            None => get(j, "keep"@) is None && get(j, "keep_like"@) is None,
        },
        names_member(j, "drop"@, drop.0),
        names_member(j, "drop_like"@, drop.1),
    ensures
        map_read(
            p,
            input,
            set,
            match keep {
                Some((names, like)) => Some(
                    means::Naming { names: texts_in(names), like: texts_in(like) },
                ),
                None => None,
            },
            means::Naming { names: texts_in(drop.0), like: texts_in(drop.1) },
        ),
{
    lemma_map_says(j, p);
    if let Some((names, like)) = keep {
        lemma_texts_in(names);
        lemma_texts_in(like);
        assert(like.len() == 0 ==> texts_in(like) =~= Seq::empty());
        let stay = p->Map_keep->0;
        assert(stay.names == texts_in(names));
        assert(stay.like =~= texts_in(like));
    }
    lemma_texts_in(drop.0);
    lemma_texts_in(drop.1);
    assert(p->Map_drop.names =~= texts_in(drop.0));
    assert(p->Map_drop.like =~= texts_in(drop.1));
    let made = p->Map_set;
    let all = each_pair(of)->List_0;
    assert forall|i: int| 0 <= i < set.len() implies (#[trigger] made[i]).0 == set[i].0 && made[i].1
        == means::Term::Field(set[i].1, None) by {
        assert(all[i] == pair(of[i]));
        assert(all[i]->List_0[0] == Json::Str(of[i].0@));
    }
}

/// What a `map` of moved columns gives is each row with them.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_moved_table(
    w: World,
    p: means::Plan,
    at: Scope,
    input: Json,
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
)
    requires
        map_read(p, input, set, keep, drop),
    ensures
        p matches means::Plan::Map { input: q, .. } && table(w, p, at) == match table(
            w,
            *q,
            at.part(0),
        ) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(rows.map_values(moved_tuple(set, keep, drop))),
        },
{
    let made = p->Map_set;
    let values = |row: Record| Seq::new(set.len(), |k: int| one(column(Value::Map(row), set[k].1)));
    assert forall|here: Scope, k: int|
        crate::told::rows::within(here, at) && 0 <= k < made.len() implies #[trigger] term_gives(
        w,
        made[k].1,
        here,
        values(here.row)[k],
    ) by {
        lemma_plain_gives(w, made[k].1, here, values(here.row)[k]);
    }
    lemma_map_on(w, p, at, values, |row: Record| true);
    if let Ok(rows) = table(w, *p->Map_input, at.part(0)) {
        let f = |t: Tuple| Tuple { row: set_on(t.row, made, keep, drop, values(t.row)), ..t };
        assert forall|t: Tuple| #[trigger] f(t) == moved_tuple(set, keep, drop)(t) by {
            assert(Seq::new(made.len(), |k: int| (made[k].0, values(t.row)[k])) =~= moved_columns(
                set,
                t.row,
            ));
        }
        assert(rows.map_values(f) =~= rows.map_values(moved_tuple(set, keep, drop)));
    }
}

/// The same as a function of the row.
pub(super) open spec fn row_maker(
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
) -> spec_fn(Record) -> Record {
    |row: Record| moved_row(set, keep, drop, row)
}

/// What it makes of a row behind its events.
pub(super) open spec fn moved_tuple(
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
) -> spec_fn(Tuple) -> Tuple {
    |t: Tuple| Tuple { row: moved_row(set, keep, drop, t.row), ..t }
}

/// What a row has under each name after it, and that it stays flat.
pub(super) proof fn lemma_moved_at(
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
    row: Record,
    s: Text,
)
    requires
        flat_row(row),
    ensures
        flat_row(moved_row(set, keep, drop, row)),
        (exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s) ==> exists|k: int|
            0 <= k < set.len() && (#[trigger] set[k]).0 == s && value_at(
                moved_row(set, keep, drop, row),
                s,
            ) == one(value_at(row, set[k].1)),
        !(exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s) ==> value_at(
            moved_row(set, keep, drop, row),
            s,
        ) == if !names_it(drop, s) && match keep {
            Some(of) => names_it(of, s),
            None => true,
        } {
            value_at(row, s)
        } else {
            Value::Missing
        },
{
    let f = |c: (Text, Value)|
        !names_it(drop, c.0) && match keep {
            Some(of) => names_it(of, c.0),
            None => true,
        };
    assert(staying(row, keep, drop) == row.filter(f));
    lemma_left(row, f, s);
    lemma_filter_names(row, f);
    let more = moved_columns(set, row);
    assert forall|i: int| 0 <= i < more.len() implies flat((#[trigger] more[i]).1) by {
        lemma_flat_reads(row, set[i].1);
        lemma_one_flat(value_at(row, set[i].1));
    }
    lemma_over_flat(row.filter(f), more);
    lemma_over(row.filter(f), more, s);
    lemma_place_named(more, s);
    if exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s {
        let k = choose|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s;
        assert(more[k].0 == s);
        assert(holds(more, s));
        let m = place(more, s);
        assert(set[m].0 == s);
        lemma_flat_reads(row, set[m].1);
    } else if holds(more, s) {
        assert(set[place(more, s)].0 == s);
    }
}

/// Where a record has a name, it is at its place, and a name it lacks is nowhere.
pub(super) proof fn lemma_place_named(r: Record, name: Text)
    ensures
        holds(r, name) ==> 0 <= place(r, name) < r.len() && r[place(r, name)].0 == name,
        forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name ==> holds(r, name),
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_named(r.drop_last(), name);
        assert forall|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name implies holds(
            r,
            name,
        ) by {
            assert(r.drop_last()[i] == r[i]);
        }
    }
}

/// The columns a sort put its keys in are the only ones that go with [`unsorted`].
pub(super) proof fn lemma_unsorted_at(row: Record, s: Text)
    ensures
        !sort_column(s) ==> value_at(unsorted(row), s) == value_at(row, s),
{
    lemma_left(row, |c: (Text, Value)| !sort_column(c.0), s);
}

/// What one row says of a command that a `map` is: it keeps the keys of the last sort,
/// it reads as what the command makes of the row, and what is said to hold no list
/// holds none.
pub(super) open spec fn row_moves(
    t: Told,
    by: Turns,
    cols: Columns,
    meant: Columns,
    after: Columns,
    sem: spec_fn(Record) -> Record,
    made: spec_fn(Record) -> Record,
    row: Record,
) -> bool {
    tidy_row(cols, row) ==> {
        &&& turn_values(by)(made(row)) == turn_values(by)(row)
        &&& row_stands(meant, sem(unsorted(row)), after, unsorted(made(row)))
        &&& singles_hold(asked(t, cols, row)) ==> singles_hold(asked(t, after, made(row)))
    }
}

/// What a command makes of each row, behind its events.
pub(super) open spec fn each_meant(sem: spec_fn(Record) -> Record, rows: Table) -> Table {
    rows.map_values(|r: Tuple| of_events(r, sem(r.row)))
}

/// A row made of another, behind the same events.
pub(super) open spec fn remade_tuple(made: spec_fn(Record) -> Record) -> spec_fn(Tuple) -> Tuple {
    |t: Tuple| Tuple { row: made(t.row), ..t }
}

/// Whether a plan gives, here, the rows that `input` gives somewhere, each made so.
pub(super) open spec fn is_remade(
    p: means::Plan,
    w: World,
    at: Scope,
    input: Json,
    made: spec_fn(Record) -> Record,
) -> bool {
    exists|q: means::Plan, there: Scope|
        says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
            Err(stop) => Err(stop),
            Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
        }
}

/// Whether a plan does so wherever it is read.
#[verifier::opaque]
pub(super) open spec fn remakes(
    input: Json,
    node: Json,
    h: How,
    made: spec_fn(Record) -> Record,
) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) ==> #[trigger] is_remade(p, w, at, input, made)
}

/// A `map` of moved columns makes each row so.
pub(super) proof fn lemma_map_remakes(
    input: Json,
    node: Json,
    h: How,
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> map_read(p, input, set, keep, drop),
    ensures
        remakes(input, node, h, row_maker(set, keep, drop)),
{
    reveal(remakes);
    let made = row_maker(set, keep, drop);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] is_remade(p, w, at, input, made) by {
        assert(map_read(p, input, set, keep, drop));
        let q = *p->Map_input;
        lemma_moved_table(w, p, at, input, set, keep, drop);
        if let Ok(rows) = table(w, q, at.part(0)) {
            assert(rows.map_values(moved_tuple(set, keep, drop)) =~= rows.map_values(
                remade_tuple(made),
            ));
        }
    }
}

/// Each row as it is.
pub(super) open spec fn same_row() -> spec_fn(Record) -> Record {
    |row: Record| row
}

/// A plan makes each row that it gives itself.
pub(super) proof fn lemma_same_remakes(input: Json, h: How)
    ensures
        remakes(input, input, h, same_row()),
{
    reveal(remakes);
    let made = same_row();
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(input, p) && is_read(h, w) implies #[trigger] is_remade(
        p,
        w,
        at,
        input,
        made,
    ) by {
        if let Ok(rows) = table(w, p, at) {
            assert(rows.map_values(remade_tuple(made)) =~= rows);
        }
    }
}

/// Rows made of tidy ones, each tidy, are a tidy table.
pub(super) proof fn lemma_tidy_remade(
    input: Json,
    node: Json,
    made: spec_fn(Record) -> Record,
    h: How,
    cols: Columns,
    after: Columns,
)
    requires
        tidy(input, h, cols),
        remakes(input, node, h, made),
        apart(after),
        forall|row: Record| #[trigger] tidy_row(cols, row) ==> tidy_row(after, made(row)),
    ensures
        tidy(node, h, after),
{
    reveal(tidy);
    reveal(remakes);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(node, p) && is_read(h, w) implies (table(w, p, at) matches Ok(out) ==> forall|
        i: int,
    |
        0 <= i < out.len() ==> tidy_row(after, (#[trigger] out[i]).row)) by {
        assert(is_remade(p, w, at, input, made));
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        if let Ok(rows) = table(w, q, there) {
            let out = rows.map_values(remade_tuple(made));
            assert forall|i: int| 0 <= i < out.len() implies tidy_row(
                after,
                (#[trigger] out[i]).row,
            ) by {
                assert(tidy_row(cols, rows[i].row));
            }
        }
    }
}

/// A plan whose rows are made of its input's, and read as what a command makes of each,
/// gives what the command gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_remade(
    input: Json,
    node: Json,
    made: spec_fn(Record) -> Record,
    h: How,
    cols: Columns,
    meant: Columns,
    after: Columns,
    series: bool,
    by: Turns,
    sem: spec_fn(Record) -> Record,
    step: spec_fn(Flow, Flow) -> bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        remakes(input, node, h, made),
        forall|row: Record| #[trigger] row_moves(h.t, by, cols, meant, after, sem, made, row),
        cols_stand(meant, after),
        forall|rows: Table| #[trigger]
            step(
                Flow { cols, rows, series },
                Flow { cols: meant, rows: each_meant(sem, rows), series },
            ),
    ensures
        gives(node, h, after, series, turned(by, then(may, standing(step)))),
{
    reveal(gives);
    reveal(tidy);
    reveal(remakes);
    let next = then(may, standing(step));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        after,
        series,
        turned(by, next),
    ) by {
        assert(is_remade(p, w, at, input, made));
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        assert(gives_so(q, h, w, there, cols, series, turned(by, may)));
        let rows = table(w, q, there)->Ok_0;
        let out = rows.map_values(remade_tuple(made));
        assert forall|i: int| 0 <= i < rows.len() implies {
            &&& (#[trigger] out[i]).row == made(rows[i].row)
            &&& out[i].behind == rows[i].behind
            &&& tidy_row(cols, rows[i].row)
            &&& row_moves(h.t, by, cols, meant, after, sem, made, rows[i].row)
        } by {
            assert(tidy_row(cols, rows[i].row));
        }
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, after, (#[trigger] out[k]).row),
        ) by {
            assert(singles_hold(asked(h.t, cols, rows[k].row)));
        }
        assert forall|found: Seq<int>| #[trigger] allowed(by, out, found) implies next(
            Flow { rows: in_turn(out, found), ..Flow { cols: after, rows: out, series } },
        ) by {
            lemma_same_turns(by, rows, out, found);
            assert(turned(by, may)(Flow { cols, rows, series }));
            let mine = in_turn(rows, found);
            let before = Flow { cols, rows: mine, series };
            assert(before == Flow { rows: mine, ..Flow { cols, rows, series } });
            assert(may(before));
            let said = Flow { cols: meant, rows: each_meant(sem, mine), series };
            assert(step(before, said));
            let last = Flow { cols: after, rows: in_turn(out, found), series };
            assert(stands_for(said, last)) by {
                assert forall|i: int| 0 <= i < said.rows.len() implies (
                #[trigger] said.rows[i]).behind == last.rows[i].behind && row_stands(
                    meant,
                    said.rows[i].row,
                    after,
                    last.rows[i].row,
                ) by {
                    assert(0 <= found[i] < rows.len());
                    assert(out[found[i]].row == made(rows[found[i]].row));
                }
            }
            assert(standing(step)(before, last));
        }
        assert(turned(by, next)(Flow { cols: after, rows: out, series }));
    }
}

/// A `map` whose rows read as what a command makes of each gives what the command gives.
pub(super) proof fn lemma_gives_moved(
    input: Json,
    node: Json,
    set: Moves,
    keep: Option<means::Naming>,
    drop: means::Naming,
    h: How,
    cols: Columns,
    meant: Columns,
    after: Columns,
    series: bool,
    by: Turns,
    sem: spec_fn(Record) -> Record,
    step: spec_fn(Flow, Flow) -> bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> map_read(p, input, set, keep, drop),
        forall|row: Record| #[trigger]
            row_moves(h.t, by, cols, meant, after, sem, row_maker(set, keep, drop), row),
        cols_stand(meant, after),
        forall|rows: Table| #[trigger]
            step(
                Flow { cols, rows, series },
                Flow { cols: meant, rows: each_meant(sem, rows), series },
            ),
    ensures
        gives(node, h, after, series, turned(by, then(may, standing(step)))),
{
    lemma_map_remakes(input, node, h, set, keep, drop);
    lemma_gives_remade(
        input,
        node,
        row_maker(set, keep, drop),
        h,
        cols,
        meant,
        after,
        series,
        by,
        sem,
        step,
        may,
    );
}

/// Rows with the same keys stand in the same orders.
pub(super) proof fn lemma_same_turns(by: Turns, rows: Table, out: Table, found: Seq<int>)
    requires
        allowed(by, out, found),
        out.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> turn_values(by)((#[trigger] out[i]).row) == turn_values(by)(
                rows[i].row,
            ),
    ensures
        allowed(by, rows, found),
{
    hide(crate::told::rows::stands);
    let values = turn_values(by);
    assert forall|i: int, j: int| #![trigger found[i], found[j]] 0 <= i < j < found.len() implies !(
    crate::told::rows::stands(
        ways(by),
        opentide_semantics::keys::as_keys(values(rows[found[i]].row)),
        opentide_semantics::keys::as_keys(values(rows[found[j]].row)),
        ways(by).len(),
    ) is After) by {
        assert(values(out[found[i]].row) == values(rows[found[i]].row));
        assert(values(out[found[j]].row) == values(rows[found[j]].row));
    }
}

/// The keys of a sort read the same where each column of them does.
pub(super) proof fn lemma_same_keys(by: Turns, a: Record, b: Record)
    requires
        flat_row(a),
        flat_row(b),
        forall|k: int|
            0 <= k < by.len() ==> value_at(a, (#[trigger] by[k]).0) == value_at(b, by[k].0),
    ensures
        turn_values(by)(a) == turn_values(by)(b),
{
    assert forall|k: int| 0 <= k < by.len() implies #[trigger] turn_values(by)(a)[k] == turn_values(
        by,
    )(b)[k] by {
        assert(value_at(a, by[k].0) == value_at(b, by[k].0));
        lemma_flat_reads(a, by[k].0);
        lemma_flat_reads(b, by[k].0);
    }
    assert(turn_values(by)(a) =~= turn_values(by)(b));
}

// Patterns of names -----------------------------------------------------------------
/// The pieces of a pattern with a star between each two.
pub(super) open spec fn starred(pieces: Seq<Text>) -> Text
    decreases pieces.len(),
{
    if pieces.len() == 0 {
        Seq::empty()
    } else if pieces.len() == 1 {
        pieces[0]
    } else {
        pieces[0] + (seq!['*'] + starred(pieces.skip(1)))
    }
}

/// Whether a module's pattern can say the pattern of these pieces: no star among them
/// that stands for itself (one in backquotes), and no `$` right behind a star, which
/// would also read the one that is put before a name with a `$`.
pub(super) open spec fn sayable(pieces: Seq<Text>) -> bool {
    &&& pieces.len() > 0
    &&& forall|i: int| 0 <= i < pieces.len() ==> !(#[trigger] pieces[i]).contains('*')
    &&& forall|i: int|
        0 < i < pieces.len() ==> !((#[trigger] pieces[i]).len() > 0 && pieces[i][0] == '$')
}

/// A text without a star, and then more.
proof fn lemma_fits_after(t: Text, more: Text, s: Text)
    requires
        !t.contains('*'),
    ensures
        fits_name(t + more, s) == (t.len() <= s.len() && s.take(t.len() as int) == t && fits_name(
            more,
            s.skip(t.len() as int),
        )),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(t + more =~= more);
        assert(s.skip(0) =~= s);
        assert(s.take(0) =~= t);
    } else {
        let all = t + more;
        assert(all[0] == t[0]);
        assert(t[0] != '*') by {
            assert(t.contains(t[0]));
        }
        assert(all.skip(1) =~= t.skip(1) + more);
        assert(!t.skip(1).contains('*')) by {
            if t.skip(1).contains('*') {
                let i = choose|i: int| 0 <= i < t.skip(1).len() && t.skip(1)[i] == '*';
                assert(t[i + 1] == '*');
            }
        }
        if s.len() > 0 {
            let rest = s.skip(1);
            lemma_fits_after(t.skip(1), more, rest);
            if t.len() <= s.len() {
                assert(rest.skip(t.len() - 1) =~= s.skip(t.len() as int));
                assert(rest.take(t.len() - 1) =~= s.take(t.len() as int).skip(1));
                assert(t =~= seq![t[0]] + t.skip(1));
                assert(s.take(t.len() as int) =~= seq![s[0]] + rest.take(t.len() - 1));
                assert(s.take(t.len() as int) == t <==> s[0] == t[0] && rest.take(t.len() - 1)
                    == t.skip(1)) by {
                    if s.take(t.len() as int) == t {
                        assert(s.take(t.len() as int)[0] == s[0]);
                    }
                }
            }
        }
    }
}

/// A star, and then more.
proof fn lemma_fits_star(more: Text, s: Text)
    ensures
        fits_name(seq!['*'] + more, s) == exists|k: int|
            0 <= k <= s.len() && fits_name(more, #[trigger] s.skip(k)),
    decreases s.len(),
{
    let all = seq!['*'] + more;
    assert(all.skip(1) =~= more);
    assert(s.skip(0) =~= s);
    if s.len() > 0 {
        lemma_fits_star(more, s.skip(1));
        if fits_name(all, s.skip(1)) {
            let k = choose|k: int|
                0 <= k <= s.skip(1).len() && fits_name(more, #[trigger] s.skip(1).skip(k));
            assert(s.skip(1).skip(k) =~= s.skip(k + 1));
        }
        if exists|k: int| 0 <= k <= s.len() && fits_name(more, #[trigger] s.skip(k)) {
            let k = choose|k: int| 0 <= k <= s.len() && fits_name(more, #[trigger] s.skip(k));
            if k > 0 {
                assert(s.skip(1).skip(k - 1) =~= s.skip(k));
            }
        }
    }
}

/// The pattern of some pieces fits the names that the pieces fit.
proof fn lemma_fits_pieces(pieces: Seq<Text>, s: Text)
    requires
        sayable(pieces),
    ensures
        fits_name(starred(pieces), s) == fits_pieces(pieces, s),
    decreases pieces.len(),
{
    let first = pieces[0];
    let none: Text = Seq::empty();
    if pieces.len() == 1 {
        lemma_fits_after(first, none, s);
        assert(first + none =~= first);
        if first.len() == s.len() {
            assert(s.take(s.len() as int) =~= s);
        }
        if s == first {
            assert(s.take(s.len() as int) =~= s);
            assert(s.skip(s.len() as int) =~= none);
        }
    } else {
        let rest = pieces.skip(1);
        assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i]).contains('*') by {
            assert(rest[i] == pieces[i + 1]);
        }
        assert forall|i: int| 0 < i < rest.len() implies !((#[trigger] rest[i]).len() > 0
            && rest[i][0] == '$') by {
            assert(rest[i] == pieces[i + 1]);
        }
        let more = seq!['*'] + starred(rest);
        lemma_fits_after(first, more, s);
        if first.len() <= s.len() {
            let left = s.skip(first.len() as int);
            lemma_fits_star(starred(rest), left);
            assert forall|k: int| 0 <= k <= left.len() implies #[trigger] left.skip(k) == s.skip(
                first.len() + k,
            ) && fits_name(starred(rest), left.skip(k)) == fits_pieces(rest, left.skip(k)) by {
                assert(left.skip(k) =~= s.skip(first.len() + k));
                lemma_fits_pieces(rest, left.skip(k));
            }
            if fits_pieces(pieces, s) {
                let k = choose|k: int|
                    first.len() <= k <= s.len() && fits_pieces(rest, #[trigger] s.skip(k));
                assert(left.skip(k - first.len()) == s.skip(k));
            }
            if fits_name(more, left) {
                let k = choose|k: int|
                    0 <= k <= left.len() && fits_name(starred(rest), #[trigger] left.skip(k));
                assert(fits_pieces(rest, s.skip(first.len() + k)));
            }
        }
    }
}

/// Behind a star a `$` more before the name changes nothing, where no piece begins with
/// one.
proof fn lemma_dollar_behind(pieces: Seq<Text>, s: Text)
    requires
        pieces.len() >= 2,
        pieces[0].len() == 0,
        sayable(pieces),
        s.len() > 0,
        s[0] == '$',
    ensures
        fits_pieces(pieces, seq!['$'] + s) == fits_pieces(pieces, s),
    decreases pieces.len(),
{
    let more = seq!['$'] + s;
    let rest = pieces.skip(1);
    assert(rest[0] == pieces[1]);
    assert forall|i: int| 0 <= i < rest.len() implies !(#[trigger] rest[i]).contains('*') by {
        assert(rest[i] == pieces[i + 1]);
    }
    assert forall|i: int| 0 < i < rest.len() implies !((#[trigger] rest[i]).len() > 0 && rest[i][0]
        == '$') by {
        assert(rest[i] == pieces[i + 1]);
    }
    assert(more.take(0) =~= pieces[0] && s.take(0) =~= pieces[0]);
    if fits_pieces(pieces, s) {
        let k = choose|k: int| 0 <= k <= s.len() && fits_pieces(rest, #[trigger] s.skip(k));
        assert(more.skip(k + 1) =~= s.skip(k));
    }
    if fits_pieces(pieces, more) {
        let k = choose|k: int| 0 <= k <= more.len() && fits_pieces(rest, #[trigger] more.skip(k));
        if k > 0 {
            assert(more.skip(k) =~= s.skip(k - 1));
        } else {
            assert(more.skip(0) =~= more);
            if rest.len() == 1 {
                assert(more == rest[0]);
                assert(rest[0][0] == '$');
            } else if rest[0].len() > 0 {
                assert(more.take(rest[0].len() as int)[0] == '$');
            } else {
                lemma_dollar_behind(rest, s);
                assert(s.skip(0) =~= s);
            }
            assert(fits_pieces(rest, s.skip(0)));
        }
    }
}

/// The pattern a module writes for some pieces fits what a name is stored under exactly
/// where the pieces fit the name.
pub(super) proof fn lemma_like_stored(pieces: Seq<Text>, name: Text)
    requires
        sayable(pieces),
        pieces.len() >= 2,
    ensures
        fits_name(doubled(starred(pieces)), doubled(name)) == fits_pieces(pieces, name),
{
    let of = starred(pieces);
    let first = pieces[0];
    lemma_fits_pieces(pieces, name);
    lemma_fits_pieces(pieces, doubled(name));
    assert(of == first + (seq!['*'] + starred(pieces.skip(1))));
    if first.len() == 0 {
        assert(of[0] == '*');
        if name.len() > 0 && name[0] == '$' {
            lemma_dollar_behind(pieces, name);
        }
    } else {
        assert(of[0] == first[0]);
        if first[0] == '$' {
            let dollar = seq!['$'];
            assert(!dollar.contains('*'));
            if name.len() > 0 && name[0] == '$' {
                let more = dollar + name;
                lemma_fits_after(dollar, of, more);
                assert(more.take(1) =~= dollar);
                assert(more.skip(1) =~= name);
            } else {
                lemma_fits_after(dollar, of, name);
                if fits_name(dollar + of, name) {
                    assert(name.take(1)[0] == '$');
                }
                if fits_pieces(pieces, name) {
                    assert(name.take(first.len() as int)[0] == '$');
                }
            }
        } else if name.len() > 0 && name[0] == '$' {
            if fits_pieces(pieces, name) {
                assert(name.take(first.len() as int)[0] == '$');
            }
            if fits_pieces(pieces, doubled(name)) {
                assert(doubled(name).take(first.len() as int)[0] == '$');
            }
        }
    }
}

// DROP ------------------------------------------------------------------------------
/// Whether a `map` drops the columns that the patterns take: each that a name may be
/// stored in as itself, no other, and none of the module's own.
pub(super) open spec fn drops(cols: Columns, of: Seq<Seq<Text>>, drop: means::Naming) -> bool {
    &&& forall|name: Text| #[trigger]
        matched_by(of, name) && (cols.open || cols.known.contains_key(name) && stored(cols, name)
            == doubled(name)) ==> names_it(drop, doubled(name))
    &&& forall|name: Text| names_it(drop, #[trigger] doubled(name)) ==> matched_by(of, name)
    &&& forall|s: Text| #[trigger] own(s) ==> !drop.names.contains(s)
}

/// Where a column is stored, no other name is.
pub(super) proof fn lemma_taken(cols: Columns, of: Seq<Seq<Text>>, name: Text)
    requires
        apart(cols),
    ensures
        taken_column(cols, of, stored(cols, name)) == matched_by(of, name),
{
    let s = stored(cols, name);
    if matched_by(of, name) {
        assert(super::stages::is_column(cols, s, name));
    }
    if taken_column(cols, of, s) {
        let other = choose|other: Text| #[trigger]
            super::stages::is_column(cols, s, other) && matched_by(of, other);
        assert(stored(cols, other) == stored(cols, name));
    }
}

/// What a row has once a command has taken or left the columns of its patterns.
pub(super) proof fn lemma_projected_at(
    cols: Columns,
    of: Seq<Seq<Text>>,
    keep: bool,
    row: Record,
    s: Text,
)
    ensures
        value_at(projected(cols, of, keep, row), s) == if taken_column(cols, of, s) == keep {
            value_at(row, s)
        } else {
            Value::Missing
        },
{
    lemma_left(row, |c: (Text, Value)| taken_column(cols, of, c.0) == keep, s);
}

/// What the module's names are, of the names a query has.
pub(super) proof fn lemma_stored_kinds(cols: Columns, name: Text)
    requires
        apart(cols),
    ensures
        stored(cols, name) == doubled(name) || own(stored(cols, name)),
        !is_own(stored(cols, name)),
        !is_own(doubled(name)),
        !own(doubled(name)),
{
    letters!["$time" "$sort." "$agg."];
    lemma_sort_own(stored(cols, name));
    lemma_sort_own(doubled(name));
    if is_own("$time"@) {
        assert("$time"@[1] == "$sort."@[1] || "$time"@[1] == "$agg."@[1]);
    }
}

/// A row of a `DROP`.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_drop_row(
    t: Told,
    by: Turns,
    cols: Columns,
    of: Seq<Seq<Text>>,
    drop: means::Naming,
    row: Record,
)
    requires
        apart(cols),
        named_turns(by),
        drops(cols, of, drop),
    ensures
        row_moves(
            t,
            by,
            cols,
            projected_columns(cols, of, false),
            projected_columns(cols, of, false),
            |row: Record| projected(cols, of, false, row),
            row_maker(Seq::empty(), None, drop),
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(
            projected_columns(cols, of, false),
            moved_row(Seq::empty(), None, drop, row),
        ),
{
    if tidy_row(cols, row) {
        let after = projected_columns(cols, of, false);
        let set: Moves = Seq::empty();
        let made = moved_row(set, None, drop, row);
        assert forall|s: Text| #[trigger] own(s) implies value_at(made, s) == value_at(row, s) by {
            lemma_moved_at(set, None, drop, row, s);
        }
        lemma_own_unmarked(row, made);
        lemma_moved_at(set, None, drop, row, Seq::empty());
        assert forall|k: int| 0 <= k < by.len() implies value_at(made, (#[trigger] by[k]).0)
            == value_at(row, by[k].0) by {
            lemma_sort_own(by[k].0);
        }
        lemma_same_keys(by, made, row);
        assert forall|name: Text| known_to(after, name) && !matched_by(of, name) implies stored(
            after,
            name,
        ) == stored(cols, name) && value_at(made, #[trigger] stored(cols, name)) == value_at(
            row,
            stored(cols, name),
        ) by {
            lemma_stored_kinds(cols, name);
            lemma_moved_at(set, None, drop, row, stored(cols, name));
        }
        let meant = projected(cols, of, false, unsorted(row));
        let own_row = unsorted(made);
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(after, meant, name) == seen(after, own_row, name)
                || !known_to(after, name) && value_at(own_row, doubled(name)) is Missing by {
            lemma_stored_kinds(cols, name);
            let s = stored(after, name);
            assert(matched_by(of, name) ==> s == doubled(name));
            assert(!matched_by(of, name) ==> s == stored(cols, name));
            lemma_unsorted_at(made, s);
            lemma_unsorted_at(made, doubled(name));
            lemma_unsorted_at(row, s);
            lemma_unsorted_at(row, doubled(name));
            lemma_projected_at(cols, of, false, unsorted(row), s);
            lemma_moved_at(set, None, drop, row, s);
            lemma_moved_at(set, None, drop, row, doubled(name));
            lemma_taken(cols, of, name);
            if matched_by(of, name) {
                if stored(cols, name) != doubled(name) || !known_to(cols, name) {
                    assert(value_at(row, doubled(name)) is Missing);
                } else {
                    letters!["$time" "@timestamp"];
                    assert("$time"@[0] != "@timestamp"@[0]);
                    assert(doubled("@timestamp"@) == "@timestamp"@);
                    assert(cols.open || cols.known.contains_key(name));
                    assert(names_it(drop, doubled(name)));
                }
                assert(value_at(made, doubled(name)) is Missing);
            } else {
                assert(s == stored(cols, name));
            }
        }
        assert forall|name: Text|
            !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
            made,
            #[trigger] doubled(name),
        ) is Missing by {
            lemma_stored_kinds(cols, name);
            lemma_moved_at(set, None, drop, row, doubled(name));
            lemma_unsorted_at(made, doubled(name));
            assert(known_to(after, name) || !known_to(after, name));
        }
        if singles_hold(asked(t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(t, after, made),
                name,
            ) is List) by {
                assert(known_to(after, name) && !matched_by(of, name));
                assert(said_single(cols, name));
                assert(!(read(asked(t, cols, row), name) is List));
                assert(value_at(made, stored(cols, name)) == value_at(row, stored(cols, name)));
                lemma_flat_reads(made, stored(cols, name));
                lemma_flat_reads(row, stored(cols, name));
            }
        }
    }
}

/// `DROP`, of a `map` that drops its columns.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_drop(
    input: Json,
    node: Json,
    of: Seq<Pattern>,
    drop: means::Naming,
    h: How,
    cols: Columns,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        named_turns(by),
        drops(cols, piece_texts(of), drop),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> map_read(p, input, Seq::empty(), None, drop),
    ensures
        gives(
            node,
            h,
            projected_columns(cols, piece_texts(of), false),
            series,
            turned(by, then(may, standing(project_step(of, false)))),
        ),
        tidy(node, h, projected_columns(cols, piece_texts(of), false)),
{
    let pieces = piece_texts(of);
    let after = projected_columns(cols, pieces, false);
    let sem = |row: Record| projected(cols, pieces, false, row);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    assert forall|row: Record| #[trigger]
        row_moves(h.t, by, cols, after, after, sem, row_maker(Seq::empty(), None, drop), row) by {
        lemma_drop_row(h.t, by, cols, pieces, drop, row);
    }
    assert forall|rows: Table| #[trigger]
        project_step(of, false)(
            Flow { cols, rows, series },
            Flow { cols: after, rows: each_meant(sem, rows), series },
        ) by {
        assert(each_meant(sem, rows) =~= rows.map_values(
            |r: Tuple| of_events(r, projected(cols, pieces, false, r.row)),
        ));
    }
    lemma_gives_moved(
        input,
        node,
        Seq::empty(),
        None,
        drop,
        h,
        cols,
        after,
        after,
        series,
        by,
        sem,
        project_step(of, false),
        may,
    );
    let made = row_maker(Seq::empty(), None, drop);
    lemma_map_remakes(input, node, h, Seq::empty(), None, drop);
    assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
        after,
        made(row),
    ) by {
        lemma_drop_row(h.t, by, cols, pieces, drop, row);
    }
    lemma_dropped_apart(cols, pieces);
    lemma_tidy_remade(input, node, made, h, cols, after);
}

/// `DROP`, of the rows as they are: each without the columns that the `map` drops.
pub(super) open spec fn dropped_step(of: Seq<Pattern>) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|drop: means::Naming|
            {
                &&& #[trigger] drops(before.cols, piece_texts(of), drop)
                &&& after.cols == projected_columns(before.cols, piece_texts(of), false)
                &&& after.series == before.series
                &&& after.rows == before.rows.map_values(
                    remade_tuple(row_maker(Seq::empty(), None, drop)),
                )
            }
}

/// The same of a table that no `SORT` left its keys in.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_gives_dropped(
    input: Json,
    node: Json,
    of: Seq<Pattern>,
    drop: means::Naming,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
)
    requires
        gives(input, h, cols, series, may),
        tidy(input, h, cols),
        drops(cols, piece_texts(of), drop),
        forall|p: means::Plan| #[trigger]
            says_plan(node, p) ==> map_read(p, input, Seq::empty(), None, drop),
    ensures
        gives(
            node,
            h,
            projected_columns(cols, piece_texts(of), false),
            series,
            then(may, dropped_step(of)),
        ),
{
    hide(row_maker);
    let made = row_maker(Seq::empty(), None, drop);
    let pieces = piece_texts(of);
    let after = projected_columns(cols, pieces, false);
    lemma_map_remakes(input, node, h, Seq::empty(), None, drop);
    reveal(gives);
    reveal(tidy);
    reveal(remakes);
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
        p,
        h,
        w,
        at,
        after,
        series,
        then(may, dropped_step(of)),
    ) by {
        assert(is_remade(p, w, at, input, made));
        let (q, there) = choose|q: means::Plan, there: Scope|
            says_plan(input, q) && table(w, p, at) == match #[trigger] table(w, q, there) {
                Err(stop) => Err(stop),
                Ok(rows) => Ok(rows.map_values(remade_tuple(made))),
            };
        assert(gives_so(q, h, w, there, cols, series, may));
        let rows = table(w, q, there)->Ok_0;
        let out = rows.map_values(remade_tuple(made));
        assert forall|k: int| 0 <= k < out.len() implies singles_hold(
            asked(h.t, after, (#[trigger] out[k]).row),
        ) by {
            assert(tidy_row(cols, rows[k].row));
            lemma_drop_row(h.t, Seq::empty(), cols, pieces, drop, rows[k].row);
            assert(singles_hold(asked(h.t, cols, rows[k].row)));
        }
        let (before, now) = (Flow { cols, rows, series }, Flow { cols: after, rows: out, series });
        assert(drops(before.cols, piece_texts(of), drop));
        assert(now.rows == before.rows.map_values(
            remade_tuple(row_maker(Seq::empty(), None, drop)),
        ));
        assert(dropped_step(of)(before, now));
        assert(may(before));
        assert(then(may, dropped_step(of))(now));
    }
}

/// A plan whose rows are tidy gives tidy rows in a module of more plans.
pub(super) proof fn lemma_tidy_more(j: Json, h: How, more: How, cols: Columns)
    requires
        more.t == h.t,
        h.named.is_prefix_of(more.named),
        tidy(j, h, cols),
    ensures
        tidy(j, more, cols),
{
    reveal(tidy);
    assert forall|w: World| #[trigger] super::staged::is_read(more, w) implies is_read(h, w) by {
        super::staged::lemma_read_less(h, more, w);
    }
}

/// The columns that a `DROP` leaves are apart.
pub(super) proof fn lemma_dropped_apart(cols: Columns, of: Seq<Seq<Text>>)
    requires
        apart(cols),
    ensures
        apart(projected_columns(cols, of, false)),
{
    let after = projected_columns(cols, of, false);
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        lemma_doubled_one(a, b);
        assert(stored(after, a) == stored(cols, a) || stored(after, a) == doubled(a));
        assert(stored(after, b) == stored(cols, b) || stored(after, b) == doubled(b));
    }
}

// KEEP ------------------------------------------------------------------------------
/// Whether a `map` keeps the columns that the patterns take, each under its own name:
/// those stored elsewhere are set, the others stay, and with them the keys of a sort.
pub(super) open spec fn keeps_say(
    cols: Columns,
    of: Seq<Seq<Text>>,
    by: Turns,
    set: Moves,
    keep: Option<means::Naming>,
) -> bool {
    &&& forall|name: Text| #[trigger]
        matched_by(of, name) && stored(cols, name) != doubled(name) ==> set.contains(
            (doubled(name), stored(cols, name)),
        )
    &&& forall|k: int| 0 <= k < set.len() ==> is_moved(cols, of, #[trigger] set[k])
    &&& match keep {
        None => forall|name: Text| #[trigger] matched_by(of, name),
        Some(stay) => {
            &&& forall|name: Text| #[trigger]
                matched_by(of, name) && known_to(cols, name) && stored(cols, name) == doubled(name)
                    ==> names_it(stay, doubled(name))
            &&& forall|name: Text| names_it(stay, #[trigger] doubled(name)) ==> matched_by(of, name)
            &&& forall|k: int| 0 <= k < by.len() ==> names_it(stay, (#[trigger] by[k]).0)
        },
    }
}

/// Whether a column is set to where a name that is taken is stored, under that name.
pub(super) open spec fn is_moved(cols: Columns, of: Seq<Seq<Text>>, one: (Text, Text)) -> bool {
    exists|name: Text| #[trigger]
        matched_by(of, name) && stored(cols, name) != doubled(name) && one == (
            doubled(name),
            stored(cols, name),
        )
}

/// Whether the columns are those that `KEEP` leaves, each stored under its own name.
pub(super) open spec fn kept_as(cols: Columns, of: Seq<Seq<Text>>, after: Columns) -> bool {
    &&& !after.clock
    &&& after.open ==> cols.open && after.ecs == cols.ecs
    &&& projected_columns(cols, of, true).open ==> after.open
    &&& forall|name: Text| #[trigger]
        after.known.contains_key(name) ==> matched_by(of, name) && after.known[name] == own_column(
            cols,
            name,
        )
    &&& forall|name: Text| #[trigger]
        matched_by(of, name) && known_to(cols, name) ==> known_to(after, name) && (
        cols.known.contains_key(name) || cols.clock && name == "@timestamp"@
            ==> after.known.contains_key(name))
}

/// A column as the query knows it, stored under its own name.
pub(super) open spec fn own_column(cols: Columns, name: Text) -> super::meaning::Column {
    super::meaning::Column {
        stored: doubled(name),
        ty: named_type(cols, name),
        single: said_single(cols, name),
    }
}

/// What stands under a name of the query in the rows of a `KEEP`.
pub(super) open spec fn kept_row(
    cols: Columns,
    of: Seq<Seq<Text>>,
    by: Turns,
    row: Record,
    made: Record,
) -> bool {
    &&& flat_row(made)
    &&& unmarked(made)
    &&& forall|name: Text|
        one(value_at(made, #[trigger] doubled(name))) == if matched_by(of, name) {
            one(value_at(row, stored(cols, name)))
        } else {
            Value::Missing
        }
    &&& forall|name: Text|
        value_at(made, #[trigger] doubled(name)) is Missing || matched_by(of, name) && known_to(
            cols,
            name,
        )
    &&& forall|k: int|
        0 <= k < by.len() ==> value_at(made, (#[trigger] by[k]).0) == value_at(row, by[k].0)
}

/// The rows of the `map` of a `KEEP` are so.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keep_made(
    by: Turns,
    cols: Columns,
    of: Seq<Seq<Text>>,
    set: Moves,
    keep: Option<means::Naming>,
    row: Record,
)
    requires
        apart(cols),
        named_turns(by),
        keeps_say(cols, of, by, set, keep),
        tidy_row(cols, row),
    ensures
        kept_row(cols, of, by, row, moved_row(set, keep, no_names(), row)),
{
    let drop = no_names();
    let made = moved_row(set, keep, drop, row);
    lemma_moved_at(set, keep, drop, row, Seq::empty());
    assert(unmarked(made)) by {
        lemma_unmarked_names();
        assert forall|c: Text| marked(c) implies #[trigger] value_at(made, c) is Missing by {
            lemma_moved_at(set, keep, drop, row, c);
            assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != c by {
                assert(is_moved(cols, of, set[k]));
            }
        }
    }
    assert forall|name: Text|
        one(value_at(made, #[trigger] doubled(name))) == if matched_by(of, name) {
            one(value_at(row, stored(cols, name)))
        } else {
            Value::Missing
        } && (value_at(made, doubled(name)) is Missing || matched_by(of, name) && known_to(
            cols,
            name,
        )) by {
        let s = doubled(name);
        lemma_moved_at(set, keep, drop, row, s);
        lemma_stored_kinds(cols, name);
        assert(!names_it(drop, s));
        assert forall|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s implies matched_by(
            of,
            name,
        ) && set[k].1 == stored(cols, name) && stored(cols, name) != s by {
            assert(is_moved(cols, of, set[k]));
            let other = choose|other: Text| #[trigger]
                matched_by(of, other) && stored(cols, other) != doubled(other) && set[k] == (
                    doubled(other),
                    stored(cols, other),
                );
            lemma_doubled_one(name, other);
        }
        if matched_by(of, name) && stored(cols, name) != s {
            let k = set.index_of((s, stored(cols, name)));
            assert(set[k].0 == s);
            lemma_one_one(value_at(row, stored(cols, name)));
            assert(known_to(cols, name));
        } else {
            assert(!(exists|k: int| 0 <= k < set.len() && (#[trigger] set[k]).0 == s));
            if !known_to(cols, name) {
                assert(value_at(row, s) is Missing);
            }
        }
    }
    assert forall|k: int| 0 <= k < by.len() implies value_at(made, (#[trigger] by[k]).0)
        == value_at(row, by[k].0) by {
        let s = by[k].0;
        lemma_sort_own(s);
        lemma_moved_at(set, keep, drop, row, s);
        assert(!names_it(drop, s));
        assert forall|m: int| 0 <= m < set.len() implies (#[trigger] set[m]).0 != s by {
            assert(is_moved(cols, of, set[m]));
        }
    }
}

/// A row that has the columns of a `KEEP` reads as what it gives.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_keep_row(
    t: Told,
    by: Turns,
    cols: Columns,
    of: Seq<Seq<Text>>,
    after: Columns,
    made: spec_fn(Record) -> Record,
    row: Record,
)
    requires
        apart(cols),
        kept_as(cols, of, after),
        tidy_row(cols, row) ==> kept_row(cols, of, by, row, made(row)),
    ensures
        row_moves(
            t,
            by,
            cols,
            projected_columns(cols, of, true),
            after,
            |row: Record| projected(cols, of, true, row),
            made,
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(after, made(row)),
{
    if tidy_row(cols, row) {
        let meant = projected_columns(cols, of, true);
        let out = made(row);
        lemma_same_keys(by, out, row);
        let said = projected(cols, of, true, unsorted(row));
        let own_row = unsorted(out);
        assert forall|name: Text| stored(after, name) == #[trigger] doubled(name) by {}
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(meant, said, name) == seen(after, own_row, name)
                || !known_to(after, name) && value_at(own_row, doubled(name)) is Missing by {
            let s = stored(meant, name);
            lemma_stored_kinds(cols, name);
            assert(stored(after, name) == doubled(name));
            assert(s == if matched_by(of, name) {
                stored(cols, name)
            } else {
                doubled(name)
            });
            lemma_unsorted_at(out, doubled(name));
            lemma_unsorted_at(row, s);
            lemma_projected_at(cols, of, true, unsorted(row), s);
            lemma_taken(cols, of, name);
            if !matched_by(of, name) && stored(cols, name) != doubled(name) {
                assert(value_at(row, doubled(name)) is Missing);
            }
            assert(one(Value::Missing) is Missing);
        }
        assert forall|name: Text|
            !known_to(after, name) || stored(after, name) != doubled(name) implies value_at(
            out,
            #[trigger] doubled(name),
        ) is Missing by {
            assert(stored(after, name) == doubled(name));
        }
        if singles_hold(asked(t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(t, after, out),
                name,
            ) is List) by {
                assert(after.known.contains_key(name));
                assert(after.known[name] == own_column(cols, name));
                assert(!(read(asked(t, cols, row), name) is List));
                assert(stored(after, name) == doubled(name));
                lemma_flat_reads(out, doubled(name));
                lemma_flat_reads(row, stored(cols, name));
            }
        }
    }
}

/// The columns after a `KEEP` stand for those it gives, and are apart.
pub(super) proof fn lemma_kept_stand(cols: Columns, of: Seq<Seq<Text>>, after: Columns)
    requires
        kept_as(cols, of, after),
    ensures
        cols_stand(projected_columns(cols, of, true), after),
        apart(after),
{
    let meant = projected_columns(cols, of, true);
    assert forall|name: Text| #[trigger] known_to(after, name) implies named_type(meant, name)
        == named_type(after, name) && said_single(meant, name) == said_single(after, name) by {
        if after.known.contains_key(name) {
            assert(matched_by(of, name));
        } else {
            assert(after.open);
            assert(known_to(cols, name));
        }
    }
    assert forall|name: Text| #[trigger] known_to(meant, name) implies known_to(after, name) by {
        if meant.known.contains_key(name) {
            assert(matched_by(of, name));
        }
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        assert(stored(after, a) == doubled(a) && stored(after, b) == doubled(b));
        lemma_doubled_one(a, b);
    }
}

/// `KEEP`, of a plan whose rows have its columns.
pub(super) proof fn lemma_gives_keep(
    input: Json,
    node: Json,
    of: Seq<Pattern>,
    made: spec_fn(Record) -> Record,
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
        kept_as(cols, piece_texts(of), after),
        remakes(input, node, h, made),
        apart(cols) ==> forall|row: Record| #[trigger]
            tidy_row(cols, row) ==> kept_row(cols, piece_texts(of), by, row, made(row)),
    ensures
        gives(node, h, after, series, turned(by, then(may, standing(project_step(of, true))))),
        tidy(node, h, after),
{
    let pieces = piece_texts(of);
    let meant = projected_columns(cols, pieces, true);
    let sem = |row: Record| projected(cols, pieces, true, row);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    lemma_kept_stand(cols, pieces, after);
    assert forall|row: Record| #[trigger]
        row_moves(h.t, by, cols, meant, after, sem, made, row) by {
        lemma_keep_row(h.t, by, cols, pieces, after, made, row);
    }
    assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
        after,
        made(row),
    ) by {
        lemma_keep_row(h.t, by, cols, pieces, after, made, row);
    }
    assert forall|rows: Table| #[trigger]
        project_step(of, true)(
            Flow { cols, rows, series },
            Flow { cols: meant, rows: each_meant(sem, rows), series },
        ) by {
        assert(each_meant(sem, rows) =~= rows.map_values(
            |r: Tuple| of_events(r, projected(cols, pieces, true, r.row)),
        ));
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
        project_step(of, true),
        may,
    );
    lemma_tidy_remade(input, node, made, h, cols, after);
}

/// `*` takes every name.
pub(super) proof fn lemma_every(pieces: Seq<Text>, name: Text)
    requires
        pieces.len() > 0,
        forall|i: int| 0 <= i < pieces.len() ==> (#[trigger] pieces[i]).len() == 0,
        pieces.len() > 1 || name.len() == 0,
    ensures
        fits_pieces(pieces, name),
    decreases pieces.len(),
{
    assert(pieces[0] =~= Seq::empty());
    if pieces.len() == 1 {
        assert(name =~= pieces[0]);
    } else {
        let rest = pieces.skip(1);
        let k = name.len() as int;
        assert(name.take(0) =~= pieces[0]);
        assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).len() == 0 by {
            assert(rest[i] == pieces[i + 1]);
        }
        lemma_every(rest, name.skip(k));
    }
}

} // verus!
