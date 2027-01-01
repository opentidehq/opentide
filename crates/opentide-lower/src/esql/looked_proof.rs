//! `LOOKUP JOIN`: that the join of the lowering gives the rows that `stages::lookup_command`
//! says of the rows of its input, in some order.
//!
//! The lowering reads only the columns of the index that a later command names
//! ([`Looked::read`]): which others the index has, no module says. So the table that it gives
//! stands for the command's on every name but those ([`is_hidden`]), and a later command names
//! none of them. Whether the index has a name that is read is an open value of the module, and
//! the theorem is of the worlds where it is answered as the index is ([`is_answered`]).
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Scope, Stop, Table, Tuple, taken};
use opentide_semantics::form;
use opentide_semantics::json::Json;
use opentide_semantics::kept_columns::{lemma_left, lemma_over};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::{self, merged, names_it, paired, staying};
use opentide_semantics::records::lemma_texts;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, in_order, key, one, over, own, place, texts, value_at,
};
use opentide_semantics::words::{Case, Clash, JoinKind, ListKey, MissingKey};
use vstd::prelude::*;

use super::chained_proof::lemma_some_order;
use super::columns_proof::{
    apart, flat, flat_row, known_to, lemma_doubled_one, lemma_flat_reads, lemma_mark_begins,
    lemma_moved_at, lemma_one_one, lemma_over_flat, lemma_place_named, lemma_sort_own,
    lemma_stored_kinds, lemma_texts_in, lemma_unmarked_names, lemma_unnamed_unmarked,
    lemma_unsorted_at, moved_row, seen, texts_in, tidy, tidy_row, unmarked,
};
use super::expanded_proof::bare;
use super::expr::open_name;
use super::fits::{named_type, said_single, singles_hold};
use super::looked::{marks, pairs_up, sets_read};
use super::meaning::{Asked, Columns, mapped, meet, read, stored};
use super::sorted_proof::{Turns, allowed, in_turn, sort_column, turned, unsorted};
use super::staged::{How, gives, gives_so, is_read, then};
use super::stages::{
    Flow, Told, asked, brought, column_of, is_column, joined_columns, joined_rows, joins,
    lookup_columns, lookup_command, of_events, picks, rearranged, written_over,
};
use super::tagged_proof::{
    Tag, flat_tags, is_tag, join_tags, lemma_filter_places, lemma_flat_made, lemma_tagged,
    lone_tags, pair_tags, right_of, row_tags, up_to,
};
use super::value::{Ty, doubled};
use crate::form::{Term, Value as _};
use crate::made::nodes::{
    each_equal, equal, is_node, lemma_join_says, lemma_map_says, lemma_reference_says, lemma_set,
};
use crate::made::{Reads as _, each, each_pair, pair, says_plan};
use crate::told::fields::lemma_open_term_taken;
use crate::told::joined::{is_pair, lacks_key, lemma_pair_columns, missing_is, read_keys};
use crate::told::met::{alone, as_one, lemma_join_keys, met, met_as};
use crate::told::plans::lemma_node;
use crate::told::rows::{lemma_map_on, set_on, within};
use crate::told::{self, kept, lemma_plain_gives, plain, second};

verus! {

/// What the lowering makes of a `LOOKUP JOIN`.
pub(super) ghost struct Looked {
    /// The index.
    pub index: Text,
    /// The columns of `ON`.
    pub on: Seq<Text>,
    /// The columns that it reads of the index beside them, if the index has them.
    pub read: Seq<Text>,
    /// What stands before the name of a column of the index while the two are joined.
    pub mark: Text,
}

/// All names that it reads of the index.
pub(super) open spec fn all_read(l: Looked) -> Seq<Text> {
    l.on + l.read
}

/// The columns under the mark, which the join drops when it is done.
pub(super) open spec fn under_names(l: Looked) -> Seq<Text> {
    all_read(l).map_values(|n: Text| l.mark + n)
}

/// What the last `map` drops.
pub(super) open spec fn dropping_marks(l: Looked) -> means::Naming {
    means::Naming { names: under_names(l), like: Seq::empty() }
}

/// Whether the index has a column that the lowering does not read.
pub(super) open spec fn is_hidden(l: Looked, name: Text) -> bool {
    lookup_columns(l.index).contains(name) && !l.on.contains(name) && !l.read.contains(name)
}

/// The open value that says whether the index has a column.
pub(super) open spec fn lookup_id(index: Text, name: Text) -> Text {
    open_name("lookup"@, Some(index.push(':') + name))
}

/// Whether it is answered as the index is, of each column that is read.
pub(super) open spec fn is_answered(e: Env, l: Looked) -> bool {
    forall|k: int|
        0 <= k < l.read.len() ==> second(e, lookup_id(l.index, #[trigger] l.read[k]))
            == !lookup_columns(l.index).contains(l.read[k])
}

/// Whether the names are ones that the lowering tells apart: no name of the index that is read
/// begins with a `$`, none of `ON` is read as another, and the mark is the module's own.
pub(super) open spec fn is_named(l: Looked, cols: Columns) -> bool {
    &&& l.on.len() > 0
    &&& "$lookup."@.is_prefix_of(l.mark)
    &&& forall|k: int| 0 <= k < l.on.len() ==> doubled(#[trigger] l.on[k]) == l.on[k]
    &&& forall|k: int|
        0 <= k < l.read.len() ==> doubled(#[trigger] l.read[k]) == l.read[k] && !l.on.contains(
            l.read[k],
        )
    &&& forall|name: Text| !l.mark.is_prefix_of(#[trigger] stored(cols, name))
}

/// Whether the rows of the index are as Elasticsearch's are: each name once, no map, and only
/// columns that the index has.
pub(super) open spec fn is_index(e: Env, l: Looked) -> bool {
    forall|j: int|
        0 <= j < (e.references)(l.index).len() ==> {
            let row = #[trigger] (e.references)(l.index)[j];
            &&& in_order(row)
            &&& flat_row(row)
            &&& forall|c: Text| #[trigger] holds(row, c) ==> lookup_columns(l.index).contains(c)
        }
}

/// Whether two values are no IPv4 address beside its own IPv6 form, `::ffff:` and it:
/// Elasticsearch holds both as that IPv6 address, and a join of the engine holds them apart.
pub(super) open spec fn same_address_same_version(a: Value, b: Value) -> bool {
    (one(a), one(b)) matches (Value::Ip(p, x), Value::Ip(r, y)) ==> (mapped(p, x) == mapped(r, y)
        ==> p == r)
}

/// What is asked of a row of the input: none of its addresses in the columns of `ON` is the
/// mapping of one of the index's, or has one there.
pub(super) open spec fn lookup_row_ok(e: Env, l: Looked, cols: Columns, row: Record) -> bool {
    forall|k: int, j: int|
        0 <= k < l.on.len() && 0 <= j < (e.references)(l.index).len() ==> same_address_same_version(
            value_at(row, stored(cols, #[trigger] l.on[k])),
            value_at(#[trigger] (e.references)(l.index)[j], l.on[k]),
        )
}

/// The same of each row that a plan gives wherever it is read.
#[verifier::opaque]
pub(super) open spec fn covers_lookup(j: Json, h: How, cols: Columns, l: Looked) -> bool {
    forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(j, p) && is_read(h, w) ==> (table(w, p, at) matches Ok(rows) ==> forall|i: int|
            0 <= i < rows.len() ==> lookup_row_ok(h.t.env, l, cols, (#[trigger] rows[i]).row))
}

/// The columns after it, as the lowering knows them.
pub(super) open spec fn looked_columns(cols: Columns, l: Looked) -> Columns {
    Columns {
        known: cols.known.union_prefer_right(
            Map::new(l.read.to_set(), |n: Text| column_of(n, Ty::Unknown, false)),
        ),
        ..cols
    }
}

/// Whether a row reads as another on every name that is not hidden.
pub(super) open spec fn row_looks(
    l: Looked,
    a: Columns,
    row: Record,
    b: Columns,
    own_row: Record,
) -> bool {
    forall|name: Text|
        !is_hidden(l, name) ==> (#[trigger] known_to(b, name) && seen(a, row, name) == seen(
            b,
            own_row,
            name,
        ) || !known_to(b, name) && value_at(own_row, doubled(name)) is Missing)
}

/// Whether the columns of `b` are as `a` knows them, but for those that are hidden. Of a column
/// that is read the lowering forgets the type, also where the index has none of that name.
pub(super) open spec fn cols_look(l: Looked, a: Columns, b: Columns) -> bool {
    forall|name: Text| #[trigger]
        known_to(b, name) && !is_hidden(l, name) ==> {
            ||| named_type(a, name) == named_type(b, name) && said_single(a, name) == said_single(
                b,
                name,
            )
            ||| l.read.contains(name) && named_type(b, name) is Unknown && !said_single(b, name)
        }
}

/// Whether a table stands for another on every name that is not hidden.
pub(super) open spec fn looks_as(l: Looked, a: Flow, b: Flow) -> bool {
    &&& cols_look(l, a.cols, b.cols)
    &&& a.series == b.series
    &&& a.rows.len() == b.rows.len()
    &&& forall|i: int|
        0 <= i < a.rows.len() ==> (#[trigger] a.rows[i]).behind == b.rows[i].behind && row_looks(
            l,
            a.cols,
            a.rows[i].row,
            b.cols,
            b.rows[i].row,
        )
}

/// `LOOKUP JOIN`, as [`lookup_command`] says it, on every name that is not hidden.
pub(super) open spec fn lookup_step(t: Told, l: Looked) -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow|
        exists|meant: Flow| #[trigger]
            lookup_command(t, l.index, l.on, before, meant) && looks_as(l, meant, after)
}

// The nodes -------------------------------------------------------------------------
/// No column.
pub(super) open spec fn no_names() -> means::Naming {
    means::Naming { names: Seq::empty(), like: Seq::empty() }
}

/// The index with its columns under the mark.
pub(super) open spec fn index_read(p: means::Plan, l: Looked) -> bool {
    p matches means::Plan::Map { input, set, keep, drop } && {
        &&& *input matches means::Plan::Reference { name, .. } && name == l.index
        &&& keep == Some(no_names())
        &&& drop == no_names()
        &&& set.len() == all_read(l).len()
        &&& forall|k: int|
            0 <= k < set.len() ==> #[trigger] set[k] == (
                l.mark + all_read(l)[k],
                means::Term::Field(doubled(all_read(l)[k]), None),
            )
    }
}

/// The join of the two.
pub(super) open spec fn join_read(p: means::Plan, input: Json, cols: Columns, l: Looked) -> bool {
    p matches means::Plan::Join { kind, left, right, on, missing, list, condition, names, clash }
        && {
        &&& kind is Left
        &&& says_plan(input, *left)
        &&& index_read(*right, l)
        &&& on.len() == l.on.len()
        &&& forall|k: int|
            0 <= k < on.len() ==> #[trigger] on[k] == (
                means::Term::Field(stored(cols, l.on[k]), None),
                means::Term::Field(l.mark + l.on[k], None),
            )
        &&& missing == Some(means::Choice::Set(MissingKey::Alone))
        &&& list == means::Choice::Set(ListKey::Missing)
        &&& condition is None
        &&& names == Map::<Text, Text>::empty()
        &&& clash == means::Choice::Set(Clash::Left)
    }
}

/// A column that is the index's, or the row's own where the index has none.
pub(super) open spec fn column_read(
    x: (Text, means::Term),
    cols: Columns,
    l: Looked,
    k: int,
) -> bool {
    &&& x.0 == doubled(l.read[k])
    &&& x.1 matches means::Term::Open(of) && of.id == lookup_id(l.index, l.read[k]) && (
    of.candidates matches Some(two) && two.len() == 2 && two[0] == means::Term::Field(
        l.mark + l.read[k],
        None,
    ) && two[1] == means::Term::Field(stored(cols, l.read[k]), None))
}

/// Whether a plan is what the lowering makes of it, of what `input` says.
pub(super) open spec fn lookup_read(p: means::Plan, input: Json, cols: Columns, l: Looked) -> bool {
    p matches means::Plan::Map { input: q, set, keep, drop } && {
        &&& join_read(*q, input, cols, l)
        &&& keep is None
        &&& drop == dropping_marks(l)
        &&& set.len() == l.read.len()
        &&& forall|k: int| 0 <= k < set.len() ==> column_read(#[trigger] set[k], cols, l, k)
    }
}

/// The `map` of the index is read as one.
pub(super) proof fn lemma_index_read(
    source: Json,
    j: Json,
    of: Seq<(String, Term)>,
    l: Looked,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        marks(of, all_read(l), l.mark),
        exists|columns: Json|
            #![trigger seq![("name"@, Json::Str(l.index)), ("columns"@, columns)]]
            is_node(
                source,
                "reference"@,
                seq![("name"@, Json::Str(l.index)), ("columns"@, columns)],
            ),
        is_node(
            j,
            "map"@,
            seq![
                ("input"@, source),
                ("set"@, each_pair(of)),
                ("keep"@, each(Seq::<String>::empty())),
            ],
        ),
    ensures
        index_read(p, l),
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like" "name" "columns"];
    let columns = choose|columns: Json|
        #![trigger seq![("name"@, Json::Str(l.index)), ("columns"@, columns)]]
        is_node(source, "reference"@, seq![("name"@, Json::Str(l.index)), ("columns"@, columns)]);
    let inner = seq![("name"@, Json::Str(l.index)), ("columns"@, columns)];
    lemma_node(source, "reference"@, inner);
    assert(inner[0].0 == "name"@ && inner[1].0 == "columns"@);
    let none = Seq::<String>::empty();
    let outer = seq![("input"@, source), ("set"@, each_pair(of)), ("keep"@, each(none))];
    lemma_node(j, "map"@, outer);
    assert(outer[0].0 == "input"@ && outer[1].0 == "set"@ && outer[2].0 == "keep"@);
    lemma_map_says(j, p);
    lemma_reference_says(source, *p->Map_input);
    lemma_texts_in(none);
    assert(texts_in(none) =~= Seq::empty());
    let keep = p->Map_keep->0;
    assert(keep.names =~= Seq::empty() && keep.like =~= Seq::empty());
    assert(keep == no_names());
    assert(p->Map_drop.names =~= Seq::empty() && p->Map_drop.like =~= Seq::empty());
    assert(p->Map_drop == no_names());
    let (set, all) = (p->Map_set, each_pair(of)->List_0);
    assert forall|k: int| 0 <= k < set.len() implies #[trigger] set[k] == (
        l.mark + all_read(l)[k],
        means::Term::Field(doubled(all_read(l)[k]), None),
    ) by {
        assert(all[k] == pair(of[k]));
        assert(all[k]->List_0[0] == Json::Str(of[k].0@));
        assert(all[k]->List_0[1] == of[k].1.formal());
    }
}

/// The join is read as one.
pub(super) proof fn lemma_join_read(
    input: Json,
    right: Json,
    j: Json,
    of: Seq<(Term, Term)>,
    cols: Columns,
    l: Looked,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        pairs_up(of, cols, l.on, l.mark),
        forall|q: means::Plan| #[trigger] says_plan(right, q) ==> index_read(q, l),
        is_node(
            j,
            "join"@,
            seq![
                ("kind"@, JoinKind::Left.formal()),
                ("left"@, input),
                ("right"@, right),
                ("on"@, each_equal(of)),
                ("missing_key"@, MissingKey::Alone.formal()),
                ("list_key"@, ListKey::Missing.formal()),
                ("clash"@, Clash::Left.formal()),
            ],
        ),
    ensures
        join_read(p, input, cols, l),
{
    letters!["node" "kind" "left" "right" "on" "missing_key" "list_key" "where" "names" "clash"];
    let parts = seq![
        ("kind"@, JoinKind::Left.formal()),
        ("left"@, input),
        ("right"@, right),
        ("on"@, each_equal(of)),
        ("missing_key"@, MissingKey::Alone.formal()),
        ("list_key"@, ListKey::Missing.formal()),
        ("clash"@, Clash::Left.formal()),
    ];
    lemma_node(j, "join"@, parts);
    assert(parts[0].0 == "kind"@ && parts[1].0 == "left"@ && parts[2].0 == "right"@);
    assert(parts[3].0 == "on"@ && parts[4].0 == "missing_key"@ && parts[5].0 == "list_key"@);
    assert(parts[6].0 == "clash"@);
    lemma_join_says(j, p);
    JoinKind::Left.lemma_reads();
    lemma_set::<MissingKey>(MissingKey::Alone, p->Join_missing->0);
    lemma_set::<ListKey>(ListKey::Missing, p->Join_list);
    lemma_set::<Clash>(Clash::Left, p->Join_clash);
    let (on, all) = (p->Join_on, each_equal(of)->List_0);
    assert forall|k: int| 0 <= k < on.len() implies #[trigger] on[k] == (
        means::Term::Field(stored(cols, l.on[k]), None),
        means::Term::Field(l.mark + l.on[k], None),
    ) by {
        assert(all[k] == equal(of[k]));
        assert(all[k]->List_0[0] == of[k].0.formal());
        assert(all[k]->List_0[1] == of[k].1.formal());
    }
}

/// The last `map` is read as one.
pub(super) proof fn lemma_lookup_read(
    joined: Json,
    j: Json,
    of: Seq<(String, Term)>,
    gone: Seq<String>,
    input: Json,
    cols: Columns,
    l: Looked,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        sets_read(of, cols, l.index, l.read, l.mark),
        texts_in(gone) == under_names(l),
        forall|q: means::Plan| #[trigger] says_plan(joined, q) ==> join_read(q, input, cols, l),
        is_node(
            j,
            "map"@,
            seq![("input"@, joined), ("set"@, each_pair(of)), ("drop"@, each(gone))],
        ),
    ensures
        lookup_read(p, input, cols, l),
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    let outer = seq![("input"@, joined), ("set"@, each_pair(of)), ("drop"@, each(gone))];
    lemma_node(j, "map"@, outer);
    assert(outer[0].0 == "input"@ && outer[1].0 == "set"@ && outer[2].0 == "drop"@);
    lemma_map_says(j, p);
    assert(form::names(each(gone)) == Some(p->Map_drop.names));
    assert(p->Map_drop.names =~= texts_in(gone)) by {
        assert forall|i: int| 0 <= i < gone.len() implies p->Map_drop.names[i]
            == #[trigger] gone[i]@ by {
            assert(each(gone)->List_0[i] == gone[i].formal());
        }
    }
    assert(p->Map_drop.like =~= Seq::empty());
    assert(p->Map_drop == dropping_marks(l));
    let (set, all) = (p->Map_set, each_pair(of)->List_0);
    assert forall|k: int| 0 <= k < set.len() implies column_read(#[trigger] set[k], cols, l, k) by {
        assert(all[k] == pair(of[k]));
        assert(all[k]->List_0[0] == Json::Str(of[k].0@));
        assert(all[k]->List_0[1] == of[k].1.formal());
    }
}

// Names -----------------------------------------------------------------------------
/// A column under the mark is none of the query's.
proof fn lemma_marked(l: Looked, cols: Columns, n: Text)
    requires
        is_named(l, cols),
    ensures
        l.mark.is_prefix_of(l.mark + n),
        own(l.mark + n),
        !sort_column(l.mark + n),
        forall|x: Text| #[trigger] doubled(x) != l.mark + n,
        forall|x: Text| !l.mark.is_prefix_of(#[trigger] doubled(x)),
{
    letters!["$lookup." "$sort."];
    let c = l.mark + n;
    assert(c.subrange(0, l.mark.len() as int) =~= l.mark);
    let first = "$lookup."@;
    assert(l.mark.subrange(0, first.len() as int) == first);
    assert(l.mark[0] == first[0] && l.mark[1] == first[1]);
    assert(c[0] == '$' && c[1] == 'l');
    if sort_column(c) {
        assert(c.subrange(0, 6) == "$sort."@);
        assert(c[1] == "$sort."@[1]);
    }
    assert forall|x: Text| #[trigger] doubled(x) != c && !l.mark.is_prefix_of(doubled(x)) by {
        let d = doubled(x);
        if l.mark.is_prefix_of(d) {
            assert(d.subrange(0, l.mark.len() as int) == l.mark);
            assert(d[0] == l.mark[0] && d[1] == l.mark[1]);
        }
        if d == c {
            assert(d[0] == '$' && d[1] == 'l');
        }
    }
}

/// Two names under the mark are two columns.
proof fn lemma_mark_one(mark: Text, a: Text, b: Text)
    ensures
        mark + a == mark + b ==> a == b,
{
    if mark + a == mark + b {
        assert((mark + a).skip(mark.len() as int) =~= a);
        assert((mark + b).skip(mark.len() as int) =~= b);
    }
}

// Records ---------------------------------------------------------------------------
/// The columns that stay, by what says which do.
proof fn lemma_staying(
    row: Record,
    keep: Option<means::Naming>,
    drop: means::Naming,
    stays: spec_fn((Text, Value)) -> bool,
)
    requires
        forall|c: (Text, Value)| #[trigger]
            stays(c) == (!nodes::names_it(drop, c.0) && match keep {
                Some(of) => nodes::names_it(of, c.0),
                None => true,
            }),
    ensures
        staying(row, keep, drop) == row.filter(stays),
{
    let written = |c: (Text, Value)|
        !nodes::names_it(drop, c.0) && match keep {
            Some(of) => nodes::names_it(of, c.0),
            None => true,
        };
    assert(staying(row, keep, drop) == row.filter(written));
    assert(written =~= stays);
}

/// A record of values under names that `to` gives.
pub(super) open spec fn record_of(
    names: Seq<Text>,
    to: spec_fn(Text) -> Text,
    of: spec_fn(Text) -> Value,
) -> Record {
    Seq::new(names.len(), |k: int| (to(names[k]), of(names[k])))
}

/// What such a record has.
proof fn lemma_record_of(
    names: Seq<Text>,
    to: spec_fn(Text) -> Text,
    of: spec_fn(Text) -> Value,
    n: Text,
)
    requires
        forall|x: Text| #[trigger] to(x) == to(n) ==> x == n,
    ensures
        holds(record_of(names, to, of), to(n)) == names.contains(n),
        names.contains(n) ==> value_at(record_of(names, to, of), to(n)) == of(n),
{
    let r = record_of(names, to, of);
    lemma_place_named(r, to(n));
    if holds(r, to(n)) {
        let k = place(r, to(n));
        assert(r[k] == (to(names[k]), of(names[k])));
        assert(names[k] == n);
    }
    if names.contains(n) {
        let k = names.index_of(n);
        assert(r[k].0 == to(n));
    }
}

/// It has no other column.
proof fn lemma_record_none(
    names: Seq<Text>,
    to: spec_fn(Text) -> Text,
    of: spec_fn(Text) -> Value,
    c: Text,
)
    requires
        forall|x: Text| #[trigger] to(x) != c,
    ensures
        !holds(record_of(names, to, of), c),
{
    let r = record_of(names, to, of);
    lemma_place_named(r, c);
    if holds(r, c) {
        let k = place(r, c);
        assert(r[k] == (to(names[k]), of(names[k])));
    }
}

/// A value that is one of a flat value's is flat.
proof fn lemma_one_flat(v: Value)
    requires
        flat(v),
    ensures
        flat(one(v)),
        one(one(v)) == one(v),
{
    lemma_one_one(v);
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is Map || items[0] is List));
            assert(one(items[0]) == items[0]);
            assert(one(v) == items[0]);
        }
    }
}

/// A part of a flat row is flat.
proof fn lemma_part_flat(row: Record, keep: spec_fn((Text, Value)) -> bool)
    requires
        flat_row(row),
    ensures
        flat_row(row.filter(keep)),
{
    broadcast use vstd::seq_lib::group_filter_ensures;

    assert forall|i: int| 0 <= i < row.filter(keep).len() implies flat(
        (#[trigger] row.filter(keep)[i]).1,
    ) by {
        let c = row.filter(keep)[i];
        assert(row.filter(keep).contains(c));
        row.lemma_filter_contains_rev(keep, c);
        assert(row.contains(c));
        let k = row.index_of(c);
        assert(row[k] == c);
    }
}

/// A row in order has of each name what it has without its nulls.
proof fn lemma_present(row: Record, n: Text)
    requires
        in_order(row),
    ensures
        value_at(nodes::stored(row), n) == value_at(row, n),
        holds(nodes::stored(row), n) ==> holds(row, n),
    decreases row.len(),
{
    reveal(Seq::filter);
    let present = |c: (Text, Value)| !(c.1 is Missing);
    if row.len() > 0 {
        let (rest, last) = (row.drop_last(), row.last());
        assert forall|i: int, j: int| 0 <= i < j < rest.len() implies texts(
            (#[trigger] rest[i]).0,
            (#[trigger] rest[j]).0,
        ) is Before by {
            assert(rest[i] == row[i] && rest[j] == row[j]);
        }
        lemma_present(rest, n);
        lemma_place_named(row, n);
        lemma_place_named(rest, n);
        let all = nodes::stored(row);
        let some = nodes::stored(rest);
        assert(some == rest.filter(present));
        if present(last) {
            assert(all == some.push(last));
            assert(all.drop_last() =~= some);
            assert(all.last() == last);
            lemma_place_named(some, n);
            if last.0 == n {
                assert(place(all, n) == all.len() - 1 && place(row, n) == row.len() - 1);
                assert(all[all.len() - 1] == last && row[row.len() - 1] == last);
            } else {
                assert(place(all, n) == place(some, n) && place(row, n) == place(rest, n));
                if holds(some, n) {
                    assert(all[place(some, n)] == some[place(some, n)]);
                }
                if holds(rest, n) {
                    assert(row[place(rest, n)] == rest[place(rest, n)]);
                }
            }
        } else {
            assert(all == some);
            if last.0 != n && holds(rest, n) {
                assert(row[place(rest, n)] == rest[place(rest, n)]);
            }
            if last.0 == n {
                if holds(rest, n) {
                    let k = place(rest, n);
                    assert(rest[k].0 == n && rest[k] == row[k]);
                    assert(texts(row[k].0, row[row.len() - 1].0) is Before);
                    lemma_texts(n, n);
                }
            }
        }
    }
}

// The row of the index ------------------------------------------------------------
/// A row of the index with its columns under the mark.
pub(super) open spec fn marked_row(l: Looked, other: Record) -> Record {
    over(
        Seq::empty(),
        record_of(all_read(l), |n: Text| l.mark + n, |n: Text| one(value_at(other, n))),
    )
}

/// What it has.
proof fn lemma_marked_row(l: Looked, cols: Columns, other: Record)
    requires
        is_named(l, cols),
        flat_row(other),
    ensures
        flat_row(marked_row(l, other)),
        forall|n: Text|
            all_read(l).contains(n) ==> #[trigger] value_at(marked_row(l, other), l.mark + n)
                == one(value_at(other, n)),
        forall|c: Text|
            !l.mark.is_prefix_of(c) ==> #[trigger] value_at(marked_row(l, other), c) is Missing,
{
    let to = |n: Text| l.mark + n;
    let of = |n: Text| one(value_at(other, n));
    let (none, more) = (Seq::<(Text, Value)>::empty(), record_of(all_read(l), to, of));
    let r = marked_row(l, other);
    assert(r == over(none, more));
    assert forall|n: Text| all_read(l).contains(n) implies #[trigger] value_at(r, l.mark + n)
        == one(value_at(other, n)) by {
        assert forall|x: Text| #[trigger] to(x) == to(n) implies x == n by {
            lemma_mark_one(l.mark, x, n);
        }
        lemma_record_of(all_read(l), to, of, n);
        assert(to(n) == l.mark + n);
        lemma_over(none, more, l.mark + n);
    }
    assert forall|c: Text| !l.mark.is_prefix_of(c) implies #[trigger] value_at(r, c) is Missing by {
        assert forall|x: Text| #[trigger] to(x) != c by {
            lemma_marked(l, cols, x);
        }
        lemma_record_none(all_read(l), to, of, c);
        lemma_over(none, more, c);
        assert(!holds(none, c));
    }
    assert forall|i: int| 0 <= i < more.len() implies flat((#[trigger] more[i]).1) by {
        let n = all_read(l)[i];
        lemma_flat_reads(other, n);
        lemma_one_flat(value_at(other, n));
    }
    lemma_over_flat(none, more);
}

/// The values that the first `map` sets in a row of the index.
spec fn index_values(l: Looked) -> spec_fn(Record) -> Seq<Value> {
    |row: Record|
        Seq::new(all_read(l).len(), |k: int| one(column(Value::Map(row), doubled(all_read(l)[k]))))
}

/// What the `map` of the index gives of a row.
proof fn lemma_index_row(l: Looked, cols: Columns, set: Seq<(Text, means::Term)>, other: Record)
    requires
        is_named(l, cols),
        in_order(other),
        flat_row(other),
        set.len() == all_read(l).len(),
        forall|k: int|
            0 <= k < set.len() ==> #[trigger] set[k] == (
                l.mark + all_read(l)[k],
                means::Term::Field(doubled(all_read(l)[k]), None),
            ),
    ensures
        set_on(
            nodes::stored(other),
            set,
            Some(no_names()),
            no_names(),
            index_values(l)(nodes::stored(other)),
        ) == marked_row(l, other),
{
    let row = nodes::stored(other);
    let none = staying(row, Some(no_names()), no_names());
    lemma_part_flat(other, |c: (Text, Value)| !(c.1 is Missing));
    assert(none =~= Seq::empty()) by {
        let never = |c: (Text, Value)| false;
        lemma_staying(row, Some(no_names()), no_names(), never);
        row.lemma_all_neg_filter_empty(never);
    }
    let values = index_values(l)(row);
    let more = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    let meant = record_of(all_read(l), |n: Text| l.mark + n, |n: Text| one(value_at(other, n)));
    assert(more =~= meant) by {
        assert forall|k: int| 0 <= k < more.len() implies more[k] == meant[k] by {
            let n = all_read(l)[k];
            lemma_plain_name(l, cols, k);
            lemma_flat_reads(row, n);
            lemma_present(other, n);
        }
    }
}

/// A name that is read is stored as it is.
proof fn lemma_plain_name(l: Looked, cols: Columns, k: int)
    requires
        is_named(l, cols),
        0 <= k < all_read(l).len(),
    ensures
        doubled(all_read(l)[k]) == all_read(l)[k],
{
    if k < l.on.len() {
        assert(all_read(l)[k] == l.on[k]);
    } else {
        assert(all_read(l)[k] == l.read[k - l.on.len()]);
    }
}

// The row of the join -----------------------------------------------------------------
/// A row beside one of the index, or alone.
pub(super) open spec fn beside_row(l: Looked, row: Record, other: Option<Record>) -> Record {
    match other {
        Some(other) => paired(row, marked_row(l, other), Clash::Left),
        None => row,
    }
}

/// What the index gives of a name for it.
pub(super) open spec fn given_of(other: Option<Record>, n: Text) -> Value {
    match other {
        Some(other) => one(value_at(other, n)),
        None => Value::Missing,
    }
}

/// What it has: the columns of the row, and those of the index under the mark.
proof fn lemma_beside(l: Looked, cols: Columns, e: Env, row: Record, other: Option<Record>)
    requires
        is_named(l, cols),
        flat_row(row),
        unmarked(row),
        other matches Some(o) ==> flat_row(o),
    ensures
        flat_row(beside_row(l, row, other)),
        forall|c: Text|
            "$lookup."@.is_prefix_of(c) && !under_names(l).contains(c) ==> #[trigger] value_at(
                beside_row(l, row, other),
                c,
            ) is Missing,
        forall|n: Text|
            all_read(l).contains(n) ==> #[trigger] value_at(beside_row(l, row, other), l.mark + n)
                == given_of(other, n),
        forall|c: Text|
            !l.mark.is_prefix_of(c) ==> #[trigger] value_at(beside_row(l, row, other), c)
                == value_at(row, c),
{
    let r = beside_row(l, row, other);
    assert forall|n: Text| l.mark.is_prefix_of(#[trigger] (l.mark + n)) by {
        lemma_marked(l, cols, n);
    }
    assert forall|c: Text|
        "$lookup."@.is_prefix_of(c) && !under_names(l).contains(c) implies #[trigger] value_at(
        r,
        c,
    ) is Missing by {
        if let Some(o) = other {
            let (to, of) = (|n: Text| l.mark + n, |n: Text| one(value_at(o, n)));
            let none: Record = Seq::empty();
            let rec = record_of(all_read(l), to, of);
            lemma_place_named(rec, c);
            assert(!holds(rec, c)) by {
                if holds(rec, c) {
                    let k = place(rec, c);
                    assert(under_names(l)[k] == rec[k].0);
                }
            }
            lemma_over(none, record_of(all_read(l), to, of), c);
            lemma_place_named(none, c);
            let m = marked_row(l, o);
            assert(value_at(m, c) is Missing);
            lemma_pair_columns(row, m, Clash::Left, c);
        }
    }
    if let Some(o) = other {
        lemma_marked_row(l, cols, o);
        let m = marked_row(l, o);
        assert forall|n: Text| all_read(l).contains(n) implies #[trigger] value_at(r, l.mark + n)
            == given_of(other, n) by {
            lemma_pair_columns(row, m, Clash::Left, l.mark + n);
            assert(value_at(m, l.mark + n) == one(value_at(o, n)));
        }
        assert forall|c: Text| !l.mark.is_prefix_of(c) implies #[trigger] value_at(r, c)
            == value_at(row, c) by {
            lemma_pair_columns(row, m, Clash::Left, c);
            assert(value_at(m, c) is Missing);
        }
        assert(r == merged(m, row));
        lemma_part_flat(row, |c: (Text, Value)| !(value_at(row, c.0) is Missing) || !holds(m, c.0));
        lemma_over_flat(
            m,
            row.filter(|c: (Text, Value)| !(value_at(row, c.0) is Missing) || !holds(m, c.0)),
        );
    }
}

/// What a column that is read is set to.
pub(super) open spec fn set_value(e: Env, l: Looked, cols: Columns, row: Record, n: Text) -> Value {
    if second(e, lookup_id(l.index, n)) {
        one(column(Value::Map(row), stored(cols, n)))
    } else {
        one(column(Value::Map(row), l.mark + n))
    }
}

/// What the last `map` sets in a row.
spec fn set_values(e: Env, l: Looked, cols: Columns) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(l.read.len(), |k: int| set_value(e, l, cols, row, l.read[k]))
}

/// The row that the lowering gives.
pub(super) open spec fn looked_row(
    e: Env,
    l: Looked,
    cols: Columns,
    row: Record,
    other: Option<Record>,
) -> Record {
    let whole = beside_row(l, row, other);
    over(
        staying(whole, None, dropping_marks(l)),
        record_of(l.read, |n: Text| doubled(n), |n: Text| set_value(e, l, cols, whole, n)),
    )
}

/// It is what the `map` makes of the row of the join.
proof fn lemma_set_row(
    e: Env,
    l: Looked,
    cols: Columns,
    set: Seq<(Text, means::Term)>,
    row: Record,
    other: Option<Record>,
)
    requires
        set.len() == l.read.len(),
        forall|k: int| 0 <= k < set.len() ==> column_read(#[trigger] set[k], cols, l, k),
    ensures
        set_on(
            beside_row(l, row, other),
            set,
            None,
            dropping_marks(l),
            set_values(e, l, cols)(beside_row(l, row, other)),
        ) == looked_row(e, l, cols, row, other),
{
    let whole = beside_row(l, row, other);
    let values = set_values(e, l, cols)(whole);
    let more = Seq::new(set.len(), |k: int| (set[k].0, values[k]));
    assert(more =~= record_of(
        l.read,
        |n: Text| doubled(n),
        |n: Text| set_value(e, l, cols, whole, n),
    )) by {
        assert forall|k: int| 0 <= k < more.len() implies (#[trigger] more[k]).0 == doubled(
            l.read[k],
        ) by {
            assert(column_read(set[k], cols, l, k));
        }
    }
}

/// A filter that holds of all leaves all.
proof fn lemma_all_kept<T>(of: Seq<T>, keep: spec_fn(T) -> bool)
    requires
        forall|i: int| 0 <= i < of.len() ==> keep(#[trigger] of[i]),
    ensures
        of.filter(keep) == of,
    decreases of.len(),
{
    reveal(Seq::filter);
    if of.len() > 0 {
        let rest = of.drop_last();
        assert forall|i: int| 0 <= i < rest.len() implies keep(#[trigger] rest[i]) by {
            assert(rest[i] == of[i]);
        }
        lemma_all_kept(rest, keep);
        assert(keep(of[of.len() - 1]));
        assert(of.filter(keep) =~= of);
    } else {
        assert(of.filter(keep) =~= of);
    }
}

/// What the row that the lowering gives has of each column of the query.
#[verifier::spinoff_prover]
proof fn lemma_looked(l: Looked, cols: Columns, e: Env, row: Record, other: Option<Record>)
    requires
        is_named(l, cols),
        is_answered(e, l),
        apart(cols),
        flat_row(row),
        unmarked(row),
        other matches Some(o) ==> flat_row(o),
    ensures
        flat_row(looked_row(e, l, cols, row, other)),
        unmarked(looked_row(e, l, cols, row, other)),
        forall|n: Text|
            l.read.contains(n) ==> #[trigger] value_at(
                looked_row(e, l, cols, row, other),
                doubled(n),
            ) == if lookup_columns(l.index).contains(n) {
                given_of(other, n)
            } else {
                one(value_at(row, stored(cols, n)))
            },
        forall|n: Text|
            !l.read.contains(n) ==> #[trigger] value_at(
                looked_row(e, l, cols, row, other),
                doubled(n),
            ) == value_at(row, doubled(n)),
        forall|n: Text|
            !l.read.contains(n) ==> value_at(
                looked_row(e, l, cols, row, other),
                #[trigger] stored(cols, n),
            ) == value_at(row, stored(cols, n)),
{
    let whole = beside_row(l, row, other);
    let (to, of) = (|n: Text| doubled(n), |n: Text| set_value(e, l, cols, whole, n));
    let more = record_of(l.read, to, of);
    let out = looked_row(e, l, cols, row, other);
    lemma_beside(l, cols, e, row, other);
    let gone = dropping_marks(l);
    let kept = staying(whole, None, gone);
    assert(out == over(kept, more));
    assert(moved_row(Seq::empty(), None, gone, whole) =~= kept) by {
        assert(over(kept, Seq::empty()) == kept);
    }
    assert forall|c: Text| #[trigger]
        value_at(kept, c) == if under_names(l).contains(c) {
            Value::Missing
        } else {
            value_at(whole, c)
        } && (!l.mark.is_prefix_of(c) ==> !under_names(l).contains(c)) by {
        lemma_moved_at(Seq::empty(), None, gone, whole, c);
        assert(names_it(gone, c) == under_names(l).contains(c));
        if under_names(l).contains(c) {
            let k = under_names(l).index_of(c);
            lemma_marked(l, cols, all_read(l)[k]);
        }
    }
    lemma_moved_at(Seq::empty(), None, gone, whole, Seq::empty());
    assert forall|a: Text, b: Text| #[trigger] to(a) == #[trigger] to(b) implies a == b by {
        lemma_doubled_one(a, b);
    }
    assert forall|i: int| 0 <= i < more.len() implies flat((#[trigger] more[i]).1) by {
        let n = l.read[i];
        lemma_flat_reads(whole, stored(cols, n));
        lemma_flat_reads(whole, l.mark + n);
        lemma_one_flat(value_at(whole, stored(cols, n)));
        lemma_one_flat(value_at(whole, l.mark + n));
    }
    lemma_over_flat(kept, more);
    assert(unmarked(out)) by {
        lemma_unmarked_names();
        assert forall|c: Text| "$lookup."@.is_prefix_of(c) implies #[trigger] value_at(
            out,
            c,
        ) is Missing by {
            assert forall|x: Text| #[trigger] to(x) != c by {}
            lemma_record_none(l.read, to, of, c);
            lemma_over(kept, more, c);
            assert(value_at(kept, c) is Missing);
        }
    }
    assert forall|n: Text| l.read.contains(n) implies #[trigger] value_at(out, doubled(n))
        == if lookup_columns(l.index).contains(n) {
        given_of(other, n)
    } else {
        one(value_at(row, stored(cols, n)))
    } by {
        lemma_record_of(l.read, to, of, n);
        lemma_over(kept, more, doubled(n));
        lemma_marked(l, cols, n);
        assert(!l.mark.is_prefix_of(doubled(n)));
        let k = l.read.index_of(n);
        assert(l.read[k] == n);
        assert(all_read(l)[l.on.len() + k] == n);
        assert(all_read(l).contains(n));
        lemma_flat_reads(whole, stored(cols, n));
        lemma_flat_reads(whole, l.mark + n);
        if let Some(o) = other {
            lemma_flat_reads(o, n);
            lemma_one_flat(value_at(o, n));
        }
    }
    assert forall|n: Text| !l.read.contains(n) implies #[trigger] value_at(out, doubled(n))
        == value_at(row, doubled(n)) by {
        lemma_record_of(l.read, to, of, n);
        lemma_over(kept, more, doubled(n));
        lemma_marked(l, cols, n);
        assert(!l.mark.is_prefix_of(doubled(n)));
        lemma_marked(l, cols, n);
    }
    assert forall|n: Text| !l.read.contains(n) implies value_at(out, #[trigger] stored(cols, n))
        == value_at(row, stored(cols, n)) by {
        lemma_stored_kinds(cols, n);
        if stored(cols, n) != doubled(n) {
            assert forall|x: Text| #[trigger] to(x) != stored(cols, n) by {
                lemma_sort_own(stored(cols, n));
            }
            lemma_record_none(l.read, to, of, stored(cols, n));
            lemma_over(kept, more, stored(cols, n));
        }
    }
}

// The row that the command gives --------------------------------------------------------
/// The row of the command, beside a row of the index or alone.
pub(super) open spec fn meant_row(
    l: Looked,
    cols: Columns,
    row: Record,
    other: Option<Record>,
) -> Record {
    let cleared = row.filter(|c: (Text, Value)| !written_over(cols, l.index, l.on, c.0));
    match other {
        Some(other) => over(cleared, brought(l.on, other)),
        None => cleared,
    }
}

/// What the index brings of a name.
proof fn lemma_brought(on_names: Seq<Text>, other: Record, n: Text)
    ensures
        value_at(brought(on_names, other), doubled(n)) == if on_names.contains(n) {
            Value::Missing
        } else {
            value_at(other, n)
        },
        holds(brought(on_names, other), doubled(n)) == (holds(other, n) && !on_names.contains(n)),
{
    let keep = |c: (Text, Value)| !on_names.contains(c.0);
    let some = other.filter(keep);
    lemma_left(other, keep, n);
    lemma_renamed(some, n);
    assert(brought(on_names, other) =~= doubled_all(some));
    lemma_place_named(some, n);
    lemma_place_named(other, n);
}

/// A record with each name doubled.
spec fn doubled_all(row: Record) -> Record {
    row.map_values(|c: (Text, Value)| (doubled(c.0), c.1))
}

/// It has under a doubled name what the record has under the name.
proof fn lemma_renamed(row: Record, n: Text)
    ensures
        holds(doubled_all(row), doubled(n)) == holds(row, n),
        value_at(doubled_all(row), doubled(n)) == value_at(row, n),
        place(doubled_all(row), doubled(n)) == place(row, n),
    decreases row.len(),
{
    lemma_place_named(row, n);
    lemma_place_named(doubled_all(row), doubled(n));
    if row.len() > 0 {
        let rest = row.drop_last();
        lemma_renamed(rest, n);
        assert(doubled_all(row).drop_last() =~= doubled_all(rest));
        lemma_doubled_one(row.last().0, n);
    }
}

/// A column of the module's own is not brought.
proof fn lemma_brought_own(on_names: Seq<Text>, other: Record, s: Text)
    requires
        own(s),
    ensures
        !holds(brought(on_names, other), s),
{
    let b = brought(on_names, other);
    lemma_place_named(b, s);
    if holds(b, s) {
        let k = place(b, s);
        let c = other.filter(|c: (Text, Value)| !on_names.contains(c.0))[k];
        assert(b[k] == (doubled(c.0), c.1));
        lemma_sort_own(s);
        lemma_own_not(c.0);
    }
}

/// A doubled name is none of the module's own.
proof fn lemma_own_not(n: Text)
    ensures
        !own(doubled(n)),
{
    lemma_sort_own(doubled(n));
}

/// What the row of the command has of a name that is not hidden.
#[verifier::spinoff_prover]
proof fn lemma_meant(l: Looked, cols: Columns, e: Env, row: Record, other: Option<Record>, n: Text)
    requires
        is_named(l, cols),
        apart(cols),
        no_row_column(cols, row, n),
        other matches Some(o) ==> forall|c: Text| #[trigger]
            holds(o, c) ==> lookup_columns(l.index).contains(c),
    ensures
        ({
            let taken_over = lookup_columns(l.index).contains(n) && !l.on.contains(n);
            let after = joined_columns(cols, l.index, l.on);
            &&& stored(after, n) == if taken_over {
                doubled(n)
            } else {
                stored(cols, n)
            }
            &&& taken_over ==> one(value_at(meant_row(l, cols, row, other), stored(after, n)))
                == given_of(other, n)
            &&& !taken_over ==> value_at(meant_row(l, cols, row, other), stored(after, n))
                == value_at(row, stored(cols, n))
        }),
{
    let taken_over = lookup_columns(l.index).contains(n) && !l.on.contains(n);
    let after = joined_columns(cols, l.index, l.on);
    let gone = |s: Text| written_over(cols, l.index, l.on, s);
    let keep = |c: (Text, Value)| !written_over(cols, l.index, l.on, c.0);
    let cleared = row.filter(keep);
    let s = stored(after, n);
    lemma_stored_kinds(cols, n);
    lemma_left(row, keep, s);
    lemma_place_named(row, s);
    if taken_over {
        assert(s == doubled(n));
        assert(value_at(cleared, s) is Missing) by {
            if stored(cols, n) == s {
                assert(is_column(cols, s, n));
                assert(gone(s));
            }
        }
        if let Some(o) = other {
            lemma_brought(l.on, o, n);
            lemma_over(cleared, brought(l.on, o), s);
            lemma_place_named(o, n);
        }
    } else {
        assert(s == stored(cols, n));
        assert(!gone(s)) by {
            if gone(s) {
                let x = choose|x: Text| #[trigger]
                    is_column(cols, s, x) && lookup_columns(l.index).contains(x) && !l.on.contains(
                        x,
                    );
                assert(stored(cols, x) == stored(cols, n));
            }
        }
        assert(value_at(cleared, s) == value_at(row, s));
        if let Some(o) = other {
            lemma_over(cleared, brought(l.on, o), s);
            if own(s) {
                lemma_brought_own(l.on, o, s);
            } else {
                lemma_brought(l.on, o, n);
            }
        }
    }
}

/// Whether the row has nothing under a name whose column is stored elsewhere.
pub(super) open spec fn no_row_column(cols: Columns, row: Record, n: Text) -> bool {
    stored(cols, n) != doubled(n) ==> value_at(row, doubled(n)) is Missing
}

/// The two read the same, and the row of the lowering is as a row must be.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_row_looks(
    t: Told,
    l: Looked,
    cols: Columns,
    row: Record,
    other: Option<Record>,
)
    requires
        is_named(l, cols),
        is_answered(t.env, l),
        apart(cols),
        tidy_row(cols, row),
        lookup_row_ok(t.env, l, cols, row),
        other matches Some(o) ==> flat_row(o) && forall|c: Text| #[trigger]
            holds(o, c) ==> lookup_columns(l.index).contains(c),
    ensures
        ({
            let after = looked_columns(cols, l);
            let out = looked_row(t.env, l, cols, row, other);
            &&& tidy_row(after, out)
            &&& row_looks(
                l,
                joined_columns(cols, l.index, l.on),
                meant_row(l, cols, unsorted(row), other),
                after,
                unsorted(out),
            )
            &&& singles_hold(asked(t, cols, row)) ==> singles_hold(asked(t, after, out))
        }),
{
    let e = t.env;
    let after = looked_columns(cols, l);
    let meant = joined_columns(cols, l.index, l.on);
    let out = looked_row(e, l, cols, row, other);
    let said = meant_row(l, cols, unsorted(row), other);
    lemma_looked(l, cols, e, row, other);
    assert forall|n: Text|
        #![trigger stored(after, n)]
        stored(after, n) == if l.read.contains(n) {
            doubled(n)
        } else {
            stored(cols, n)
        } && known_to(after, n) == (known_to(cols, n) || l.read.contains(n)) by {
        assert(l.read.to_set().contains(n) == l.read.contains(n));
    }
    assert forall|n: Text| !known_to(after, n) || stored(after, n) != doubled(n) implies value_at(
        out,
        #[trigger] doubled(n),
    ) is Missing by {
        assert(stored(after, n) == stored(after, n));
        assert(value_at(row, doubled(n)) is Missing);
    }
    assert(tidy_row(after, out));
    assert forall|name: Text| !is_hidden(l, name) implies #[trigger] known_to(after, name) && seen(
        meant,
        said,
        name,
    ) == seen(after, unsorted(out), name) || !known_to(after, name) && value_at(
        unsorted(out),
        doubled(name),
    ) is Missing by {
        assert(stored(after, name) == stored(after, name));
        lemma_stored_kinds(cols, name);
        lemma_unsorted_at(out, doubled(name));
        lemma_unsorted_at(out, stored(cols, name));
        lemma_unsorted_at(row, doubled(name));
        lemma_unsorted_at(row, stored(cols, name));
        if known_to(after, name) {
            lemma_meant(l, cols, e, unsorted(row), other, name);
            lemma_one_one(value_at(row, stored(cols, name)));
            if let Some(o) = other {
                lemma_one_one(value_at(o, name));
            }
        }
    }
    if singles_hold(asked(t, cols, row)) {
        assert forall|n: Text| said_single(after, n) implies !(#[trigger] read(
            asked(t, after, out),
            n,
        ) is List) by {
            assert(stored(after, n) == stored(after, n));
            assert(l.read.to_set().contains(n) == l.read.contains(n));
            assert(!l.read.contains(n));
            assert(said_single(cols, n));
            assert(!(read(asked(t, cols, row), n) is List));
            lemma_flat_reads(row, stored(cols, n));
            lemma_flat_reads(out, stored(cols, n));
        }
    }
}

// Which rows meet --------------------------------------------------------------------
/// Two values are equal in Elasticsearch where they are equal as keys, neither is null, and
/// neither is a list.
#[verifier::spinoff_prover]
proof fn lemma_meet(q: Asked, a: Value, b: Value)
    requires
        flat(a),
        flat(b),
        same_address_same_version(a, b),
    ensures
        ({
            let as_read = |v: Value|
                if one(v) is List {
                    Value::Missing
                } else {
                    v
                };
            (meet(q, opentide_esql::reading::Compare::Eq, a, b) is True) == (!(one(
                as_read(a),
            ) is Missing) && key(as_read(a)) == key(as_read(b)))
        }),
{
    lemma_one_flat(a);
    lemma_one_flat(b);
    lemma_one_key_of(a);
    lemma_one_key_of(b);
    let (x, y) = (one(a), one(b));
    if !(x is Missing || y is Missing || x is List || y is List) {
        match (x, y) {
            (Value::Ip(p, m), Value::Ip(r, n)) => {
                assert(mapped(p, m) == mapped(r, n) <==> p == r && m == n);
            },
            _ => {
                let p = plain(
                    super::meaning::test_op(opentide_esql::reading::Compare::Eq),
                    Case::Exact,
                );
                assert(one(x) == x && one(y) == y);
                assert(opentide_semantics::test::compare(q.env, q.own, p, x, y)
                    == opentide_semantics::test::said(key(x) == key(y))) by {
                    reveal(opentide_semantics::test::compare);
                }
            },
        }
    }
}

/// A flat value has the key of its only element, and a null no other's.
proof fn lemma_one_key_of(v: Value)
    requires
        flat(v),
    ensures
        key(v) == key(one(v)),
        (key(one(v)) is Missing) == (one(v) is Missing),
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            assert(!(items[0] is Map || items[0] is List));
            assert(one(items[0]) == items[0]);
        }
    }
}

/// The values of the keys of a row.
spec fn left_values(l: Looked, cols: Columns) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(l.on.len(), |k: int| one(column(Value::Map(row), stored(cols, l.on[k]))))
}

/// The same of a row of the index.
spec fn right_values(l: Looked) -> spec_fn(Record) -> Seq<Value> {
    |row: Record| Seq::new(l.on.len(), |k: int| one(column(Value::Map(row), l.mark + l.on[k])))
}

/// Whether the join takes two rows for a pair.
spec fn are_pair(l: Looked, cols: Columns, row: Record, marked: Record) -> bool {
    is_pair(
        MissingKey::Alone,
        read_keys(ListKey::Missing, left_values(l, cols)(row)),
        read_keys(ListKey::Missing, right_values(l)(marked)),
    )
}

/// It does where the command joins them.
#[verifier::spinoff_prover]
proof fn lemma_pairs(t: Told, l: Looked, cols: Columns, row: Record, j: int)
    requires
        is_named(l, cols),
        apart(cols),
        flat_row(row),
        lookup_row_ok(t.env, l, cols, row),
        is_index(t.env, l),
        0 <= j < (t.env.references)(l.index).len(),
    ensures
        ({
            let other = (t.env.references)(l.index)[j];
            are_pair(l, cols, row, marked_row(l, other)) == joins(
                t,
                cols,
                l.on,
                unsorted(row),
                other,
            )
        }),
{
    let other = (t.env.references)(l.index)[j];
    let m = marked_row(l, other);
    let q = asked(t, cols, unsorted(row));
    lemma_marked_row(l, cols, other);
    let (a, b) = (left_values(l, cols)(row), right_values(l)(m));
    let (x, y) = (read_keys(ListKey::Missing, a), read_keys(ListKey::Missing, b));
    let equal = |i: int|
        meet(
            q,
            opentide_esql::reading::Compare::Eq,
            value_at(unsorted(row), stored(cols, l.on[i])),
            value_at(other, l.on[i]),
        ) is True;
    assert forall|i: int| 0 <= i < l.on.len() implies #[trigger] equal(i) == (!(one(
        x[i],
    ) is Missing) && key(x[i]) == key(y[i])) by {
        let n = l.on[i];
        assert(all_read(l)[i] == n);
        assert(all_read(l).contains(n));
        lemma_stored_kinds(cols, n);
        lemma_unsorted_at(row, stored(cols, n));
        lemma_flat_reads(row, stored(cols, n));
        lemma_flat_reads(other, n);
        lemma_flat_reads(m, l.mark + n);
        let (v, u) = (value_at(row, stored(cols, n)), value_at(other, n));
        lemma_one_flat(v);
        lemma_one_flat(u);
        assert(same_address_same_version(v, u));
        lemma_meet(q, one(v), one(u));
        lemma_meet(q, v, u);
        assert(a[i] == one(v) && b[i] == one(u));
    }
    let (p, r) = (opentide_semantics::keys::as_keys(x), opentide_semantics::keys::as_keys(y));
    if joins(t, cols, l.on, unsorted(row), other) {
        assert forall|i: int| 0 <= i < x.len() implies !(one(#[trigger] x[i]) is Missing) && key(
            x[i],
        ) == key(y[i]) by {
            assert(l.on[i] == l.on[i]);
            assert(equal(i));
        }
        assert(p =~= r);
        assert(!lacks_key(x));
    }
    if are_pair(l, cols, row, m) {
        assert forall|i: int| 0 <= i < l.on.len() implies meet(
            q,
            opentide_esql::reading::Compare::Eq,
            value_at(unsorted(row), stored(cols, #[trigger] l.on[i])),
            value_at(other, l.on[i]),
        ) is True by {
            assert(p[i] == key(x[i]) && r[i] == key(y[i]));
            assert(!(one(x[i]) is Missing));
            assert(equal(i));
        }
    }
}

// The rows of a table -----------------------------------------------------------------
/// The row of a tag, as the join gives it.
spec fn joined_by(rows: Table, right: Table, t: Tag) -> Tuple {
    match t.1 {
        Some(j) => as_one(rows[t.0], right[j], Clash::Left),
        None => rows[t.0],
    }
}

/// What a left join gives, by the places of its rows.
#[verifier::spinoff_prover]
proof fn lemma_join_tags(
    rows: Table,
    right: Table,
    pair: spec_fn(Record, Record) -> bool,
    meets: spec_fn(int, int) -> bool,
)
    requires
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < right.len() ==> #[trigger] meets(i, j) == pair(
                rows[i].row,
                right[j].row,
            ),
    ensures
        met_as(JoinKind::Left, rows, right, pair, Clash::Left) == join_tags(
            rows.len(),
            right.len(),
            meets,
        ).map_values(|t: Tag| joined_by(rows, right, t)),
{
    let (n, m) = (rows.len(), right.len());
    let make = |t: Tag| joined_by(rows, right, t);
    let by_pair = |i: int| pair_tags(m, meets, i);
    let found = |i: int| kept(right, |row: Record| pair(rows[i].row, row));
    assert forall|i: int| 0 <= i < n implies {
        &&& #[trigger] found(i) == right_of(m, meets, i).map_values(|j: int| right[j])
        &&& found(i).len() == right_of(m, meets, i).len()
    } by {
        let there = |j: int| meets(i, j);
        let test = |row: Record| pair(rows[i].row, row);
        let whole = |one: Tuple| test(one.row);
        lemma_filter_places(right, whole, there);
        assert(kept(right, test) == right.filter(whole));
    }
    lemma_flat_made(up_to(n), by_pair, make);
    let each = Seq::new(
        n,
        |i: int|
            kept(right, |row: Record| pair(rows[i].row, row)).map_values(
                |r: Tuple| as_one(rows[i], r, Clash::Left),
            ),
    );
    let tagged = up_to(n).map_values(|i: int| by_pair(i).map_values(make));
    assert(each =~= tagged) by {
        assert forall|i: int| 0 <= i < n implies #[trigger] each[i] == tagged[i] by {
            assert(up_to(n)[i] == i);
            assert(each[i] == found(i).map_values(|r: Tuple| as_one(rows[i], r, Clash::Left)));
            assert(each[i] =~= by_pair(i).map_values(make));
        }
    }
    assert(met(rows, right, pair, Clash::Left) == each.flatten());
    let lonely = |i: int| right_of(m, meets, i).len() == 0;
    let unmet = |one: Tuple| kept(right, |row: Record| pair(one.row, row)).len() == 0;
    assert forall|i: int| 0 <= i < n implies #[trigger] lonely(i) == unmet(rows[i]) by {
        assert(found(i).len() == right_of(m, meets, i).len());
    }
    lemma_filter_places(rows, unmet, lonely);
    assert(alone(rows, right, pair) == rows.filter(unmet)) by {
        let other = |one: Record| kept(right, |row: Record| pair(one, row)).len() == 0;
        assert((|one: Tuple| other(one.row)) =~= unmet);
    }
    assert(alone(rows, right, pair) =~= lone_tags(n, m, meets).map_values(make));
    assert(met_as(JoinKind::Left, rows, right, pair, Clash::Left) =~= join_tags(
        n,
        m,
        meets,
    ).map_values(make));
}

/// The row of the index that a tag speaks of.
pub(super) open spec fn other_of(refs: Seq<Record>, t: Tag) -> Option<Record> {
    match t.1 {
        Some(j) => Some(refs[j]),
        None => None,
    }
}

/// The row of a tag, as the command gives it.
spec fn meant_by(l: Looked, cols: Columns, rows: Table, refs: Seq<Record>, t: Tag) -> Tuple {
    of_events(bare(rows[t.0]), meant_row(l, cols, bare(rows[t.0]).row, other_of(refs, t)))
}

/// What the command gives of the rows in an order, by the places of its rows.
#[verifier::spinoff_prover]
proof fn lemma_command_tags(
    t: Told,
    l: Looked,
    cols: Columns,
    rows: Table,
    order: Seq<int>,
    meets: spec_fn(int, int) -> bool,
)
    requires
        opentide_semantics::env::is_order(order, rows.len()),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < (t.env.references)(l.index).len() ==> #[trigger] meets(
                i,
                j,
            ) == joins(t, cols, l.on, unsorted(rows[i].row), (t.env.references)(l.index)[j]),
    ensures
        ({
            let refs = (t.env.references)(l.index);
            in_turn(rows, order).map_values(
                |r: Tuple| joined_rows(t, cols, l.index, l.on, r, refs),
            ).flatten() == flat_tags(order, |i: int| row_tags(refs.len(), meets, i)).map_values(
                |g: Tag| meant_by(l, cols, rows, refs, g),
            )
        }),
{
    let refs = (t.env.references)(l.index);
    let m = refs.len();
    let by_row = |i: int| row_tags(m, meets, i);
    let make = |g: Tag| meant_by(l, cols, rows, refs, g);
    lemma_flat_made(order, by_row, make);
    let given = in_turn(rows, order).map_values(
        |r: Tuple| joined_rows(t, cols, l.index, l.on, r, refs),
    );
    let tagged = order.map_values(|i: int| by_row(i).map_values(make));
    assert(given =~= tagged) by {
        assert forall|k: int| 0 <= k < order.len() implies #[trigger] given[k] == tagged[k] by {
            let i = order[k];
            let left = bare(rows[i]);
            assert(in_turn(rows, order)[k] == left);
            let there = |j: int| meets(i, j);
            let test = |other: Record| joins(t, cols, l.on, left.row, other);
            lemma_filter_places(refs, test, there);
            let found = refs.filter(test);
            assert(found.len() == right_of(m, meets, i).len());
            assert(given[k] == joined_rows(t, cols, l.index, l.on, left, refs));
            assert(given[k] =~= by_row(i).map_values(make));
        }
    }
}

// The plan ----------------------------------------------------------------------------
/// What the lowering's plan gives of the rows of its input.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
proof fn lemma_lookup_table(
    p: means::Plan,
    input: Json,
    h: How,
    cols: Columns,
    l: Looked,
    w: World,
    at: Scope,
    rows: Table,
    meets: spec_fn(int, int) -> bool,
)
    requires
        lookup_read(p, input, cols, l),
        is_named(l, cols),
        is_index(w.env, l),
        table(w, *(*p->Map_input)->Join_left, at.part(0).part(0)) == Ok::<Table, Stop>(rows),
        forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < (w.env.references)(l.index).len() ==> #[trigger] meets(
                i,
                j,
            ) == are_pair(l, cols, rows[i].row, marked_row(l, (w.env.references)(l.index)[j])),
    ensures
        ({
            let refs = (w.env.references)(l.index);
            table(w, p, at) == Ok::<Table, Stop>(
                join_tags(rows.len(), refs.len(), meets).map_values(
                    |g: Tag|
                        Tuple {
                            row: looked_row(w.env, l, cols, rows[g.0].row, other_of(refs, g)),
                            behind: rows[g.0].behind,
                        },
                ),
            )
        }),
{
    let refs = (w.env.references)(l.index);
    let join = *p->Map_input;
    let index = *join->Join_right;
    let set = index->Map_set;
    let there = at.part(0).part(1);
    let source = *index->Map_input;
    // The index.
    opentide_semantics::equation::reference_is(w, source, there.part(0));
    let own_rows = nodes::unbacked(refs.map_values(|row: Record| nodes::stored(row)));
    assert forall|here: Scope, k: int|
        within(here, there) && 0 <= k < set.len() implies #[trigger] told::gives(
        w,
        set[k].1,
        here,
        index_values(l)(here.row)[k],
    ) by {
        lemma_plain_gives(w, set[k].1, here, index_values(l)(here.row)[k]);
    }
    lemma_map_on(w, index, there, index_values(l), |r: Record| true);
    let right = Seq::new(
        refs.len(),
        |j: int| Tuple { row: marked_row(l, refs[j]), behind: Set::empty() },
    );
    assert(table(w, index, there) == Ok::<Table, Stop>(right)) by {
        let made = own_rows.map_values(
            |t: Tuple|
                Tuple {
                    row: set_on(
                        t.row,
                        set,
                        index->Map_keep,
                        index->Map_drop,
                        index_values(l)(t.row),
                    ),
                    ..t
                },
        );
        assert(made =~= right) by {
            assert forall|j: int| 0 <= j < refs.len() implies #[trigger] made[j] == right[j] by {
                lemma_index_row(l, cols, set, refs[j]);
                assert(own_rows[j].row == nodes::stored(refs[j]));
            }
        }
    }
    // The join.
    let on = join->Join_on;
    let (lefts, rights) = (left_values(l, cols), right_values(l));
    assert forall|here: Scope, k: int|
        within(here, at.part(0)) && 0 <= k < on.len() implies #[trigger] told::gives(
        w,
        on[k].0,
        here,
        lefts(here.row)[k],
    ) by {
        lemma_plain_gives(w, on[k].0, here, lefts(here.row)[k]);
    }
    assert forall|here: Scope, k: int|
        within(here, at.part(0)) && 0 <= k < on.len() implies #[trigger] told::gives(
        w,
        on[k].1,
        here,
        rights(here.row)[k],
    ) by {
        lemma_plain_gives(w, on[k].1, here, rights(here.row)[k]);
    }
    let pair = |a: Record, b: Record|
        is_pair(
            MissingKey::Alone,
            read_keys(ListKey::Missing, lefts(a)),
            read_keys(ListKey::Missing, rights(b)),
        ) && (|a: Record, b: Record| true)(a, b);
    lemma_join_keys(
        w,
        join,
        at.part(0),
        MissingKey::Alone,
        ListKey::Missing,
        lefts,
        rights,
        |a: Record, b: Record| true,
        |r: Record| true,
        |r: Record| true,
    );
    assert(table(w, join, at.part(0)) == Ok::<Table, Stop>(
        met_as(JoinKind::Left, rows, right, pair, Clash::Left),
    ));
    lemma_join_tags(rows, right, pair, meets);
    let tags = join_tags(rows.len(), refs.len(), meets);
    let joined = tags.map_values(|g: Tag| joined_by(rows, right, g));
    // The columns that are read.
    let sets = p->Map_set;
    let values = set_values(w.env, l, cols);
    assert forall|here: Scope, k: int|
        within(here, at) && 0 <= k < sets.len() implies #[trigger] told::gives(
        w,
        sets[k].1,
        here,
        values(here.row)[k],
    ) by {
        assert(column_read(sets[k], cols, l, k));
        let of = sets[k].1->Open_0;
        let two = of.candidates->0;
        let n = l.read[k];
        lemma_plain_gives(w, two[0], here, one(column(Value::Map(here.row), l.mark + n)));
        lemma_plain_gives(w, two[1], here, one(column(Value::Map(here.row), stored(cols, n))));
        lemma_open_term_taken(w, of, here, values(here.row)[k]);
    }
    lemma_map_on(w, p, at, values, |r: Record| true);
    let out = joined.map_values(
        |t: Tuple| Tuple { row: set_on(t.row, sets, p->Map_keep, p->Map_drop, values(t.row)), ..t },
    );
    let said = tags.map_values(
        |g: Tag|
            Tuple {
                row: looked_row(w.env, l, cols, rows[g.0].row, other_of(refs, g)),
                behind: rows[g.0].behind,
            },
    );
    assert(table(w, p, at) == Ok::<Table, Stop>(out));
    lemma_all_tags(rows.len(), refs.len(), meets);
    assert(out =~= said) by {
        assert forall|k: int| 0 <= k < tags.len() implies #[trigger] out[k] == said[k] by {
            let g = tags[k];
            assert(is_tag(rows.len(), refs.len(), meets, g));
            let one_row = joined_by(rows, right, g);
            assert(joined[k] == one_row);
            let row = rows[g.0].row;
            assert(one_row.row == beside_row(l, row, other_of(refs, g)));
            assert(one_row.behind =~= rows[g.0].behind);
            lemma_set_row(w.env, l, cols, sets, row, other_of(refs, g));
        }
    }
}

/// Each place of the join is one of two rows that meet, or of a row that meets none.
proof fn lemma_all_tags(n: nat, m: nat, meets: spec_fn(int, int) -> bool)
    ensures
        forall|k: int|
            0 <= k < join_tags(n, m, meets).len() ==> is_tag(
                n,
                m,
                meets,
                #[trigger] join_tags(n, m, meets)[k],
            ),
{
    assert(opentide_semantics::env::is_order(up_to(n), n));
    let places = lemma_tagged(n, up_to(n), m, meets);
}

/// Whether a plan gives the rows of the command in every order, whatever they are put by.
pub(super) open spec fn lookup_wide(
    j: Json,
    h: How,
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    l: Looked,
) -> bool {
    forall|next: Turns| #[trigger]
        gives(j, h, cols, series, turned(next, then(may, lookup_step(h.t, l))))
}

/// The join of the lowering gives what `LOOKUP JOIN` does, in whatever order it is read.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub(super) proof fn lemma_gives_lookup(
    input: Json,
    node: Json,
    h: How,
    cols: Columns,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
    l: Looked,
)
    requires
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        covers_lookup(input, h, cols, l),
        is_named(l, cols),
        is_answered(h.t.env, l),
        is_index(h.t.env, l),
        forall|p: means::Plan| #[trigger] says_plan(node, p) ==> lookup_read(p, input, cols, l),
    ensures
        lookup_wide(node, h, looked_columns(cols, l), series, may, l),
        tidy(node, h, looked_columns(cols, l)),
{
    hide(tidy_row);
    hide(lookup_row_ok);
    hide(row_looks);
    hide(looked_row);
    hide(meant_row);
    hide(unsorted);
    hide(singles_hold);
    hide(join_tags);
    hide(flat_tags);
    hide(are_pair);
    hide(joins);
    hide(is_index);
    reveal(gives);
    reveal(tidy);
    reveal(covers_lookup);
    let after = looked_columns(cols, l);
    let meant = joined_columns(cols, l.index, l.on);
    let refs = (h.t.env.references)(l.index);
    lemma_after(l, cols);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger table(w, p, at)]
        says_plan(node, p) && is_read(h, w) implies {
        &&& table(w, p, at) matches Ok(out)
        &&& forall|k: int|
            0 <= k < out.len() ==> tidy_row(after, (#[trigger] out[k]).row) && singles_hold(
                asked(h.t, after, out[k].row),
            )
        &&& forall|next: Turns| #[trigger]
            turned(next, then(may, lookup_step(h.t, l)))(Flow { cols: after, rows: out, series })
    } by {
        assert(lookup_read(p, input, cols, l));
        let q = *(*p->Map_input)->Join_left;
        let there = at.part(0).part(0);
        assert(says_plan(input, q));
        assert(gives_so(q, h, w, there, cols, series, turned(by, may)));
        let rows = table(w, q, there)->Ok_0;
        let meets = |i: int, j: int| are_pair(l, cols, rows[i].row, marked_row(l, refs[j]));
        lemma_lookup_table(p, input, h, cols, l, w, at, rows, meets);
        let tags = join_tags(rows.len(), refs.len(), meets);
        let out = table(w, p, at)->Ok_0;
        lemma_all_tags(rows.len(), refs.len(), meets);
        assert forall|k: int| 0 <= k < tags.len() implies {
            let g = #[trigger] tags[k];
            &&& 0 <= g.0 < rows.len()
            &&& out[k].behind == rows[g.0].behind
            &&& tidy_row(after, out[k].row)
            &&& singles_hold(asked(h.t, after, out[k].row))
            &&& row_looks(
                l,
                meant,
                meant_row(l, cols, unsorted(rows[g.0].row), other_of(refs, g)),
                after,
                unsorted(out[k].row),
            )
        } by {
            let g = tags[k];
            assert(is_tag(rows.len(), refs.len(), meets, g));
            assert(tidy_row(cols, rows[g.0].row));
            assert(lookup_row_ok(h.t.env, l, cols, rows[g.0].row));
            assert(singles_hold(asked(h.t, cols, rows[g.0].row)));
            reveal(is_index);
            lemma_row_looks(h.t, l, cols, rows[g.0].row, other_of(refs, g));
        }
        let first = lemma_some_order(by, rows);
        assert(turned(by, may)(Flow { cols, rows, series }));
        let prior = Flow { cols, rows: in_turn(rows, first), series };
        assert(prior == Flow { rows: in_turn(rows, first), ..Flow { cols, rows, series } });
        assert(may(prior));
        assert forall|i: int, j: int|
            0 <= i < rows.len() && 0 <= j < refs.len() implies #[trigger] meets(i, j) == joins(
            h.t,
            cols,
            l.on,
            unsorted(rows[i].row),
            refs[j],
        ) by {
            assert(tidy_row(cols, rows[i].row));
            assert(lookup_row_ok(h.t.env, l, cols, rows[i].row));
            reveal(tidy_row);
            lemma_pairs(h.t, l, cols, rows[i].row, j);
        }
        lemma_command_tags(h.t, l, cols, rows, first, meets);
        let places = lemma_tagged(rows.len(), first, refs.len(), meets);
        let given = flat_tags(first, |i: int| row_tags(refs.len(), meets, i));
        let all = prior.rows.map_values(
            |r: Tuple| joined_rows(h.t, cols, l.index, l.on, r, refs),
        ).flatten();
        assert(all == given.map_values(|g: Tag| meant_by(l, cols, rows, refs, g)));
        assert forall|next: Turns| #[trigger]
            turned(next, then(may, lookup_step(h.t, l)))(
                Flow { cols: after, rows: out, series },
            ) by {
            assert forall|found: Seq<int>| #[trigger] allowed(next, out, found) implies then(
                may,
                lookup_step(h.t, l),
            )(Flow { rows: in_turn(out, found), ..Flow { cols: after, rows: out, series } }) by {
                let picked = Seq::new(found.len(), |i: int| places[found[i]]);
                let said = Flow {
                    cols: meant,
                    rows: Seq::new(found.len(), |i: int| all[picked[i]]),
                    series,
                };
                assert(picks(all, said.rows, picked)) by {
                    assert forall|a: int, b: int| 0 <= a < b < picked.len() implies picked[a]
                        != picked[b] by {
                        assert(found[a] != found[b]);
                        assert(0 <= found[a] < out.len() && 0 <= found[b] < out.len());
                    }
                }
                assert(rearranged(all, said.rows));
                assert(lookup_command(h.t, l.index, l.on, prior, said));
                let last = Flow { cols: after, rows: in_turn(out, found), series };
                assert(looks_as(l, said, last)) by {
                    assert forall|i: int| 0 <= i < said.rows.len() implies (
                    #[trigger] said.rows[i]).behind == last.rows[i].behind && row_looks(
                        l,
                        meant,
                        said.rows[i].row,
                        after,
                        last.rows[i].row,
                    ) by {
                        assert(0 <= found[i] < out.len());
                        let g = tags[found[i]];
                        assert(given[picked[i]] == g);
                        assert(all[picked[i]] == meant_by(l, cols, rows, refs, g));
                    }
                }
                assert(lookup_step(h.t, l)(prior, last));
            }
        }
    }
    assert forall|next: Turns| #[trigger]
        gives(node, h, after, series, turned(next, then(may, lookup_step(h.t, l)))) by {
        assert forall|p: means::Plan, w: World, at: Scope|
            says_plan(node, p) && is_read(h, w) implies #[trigger] gives_so(
            p,
            h,
            w,
            at,
            after,
            series,
            turned(next, then(may, lookup_step(h.t, l))),
        ) by {
            assert(table(w, p, at) is Ok);
        }
    }
}

/// The columns after it are apart, and as the command's are.
proof fn lemma_after(l: Looked, cols: Columns)
    requires
        apart(cols),
        is_named(l, cols),
    ensures
        apart(looked_columns(cols, l)),
        cols_look(l, joined_columns(cols, l.index, l.on), looked_columns(cols, l)),
{
    let after = looked_columns(cols, l);
    assert forall|n: Text|
        #![trigger stored(after, n)]
        stored(after, n) == if l.read.contains(n) {
            doubled(n)
        } else {
            stored(cols, n)
        } by {
        assert(l.read.to_set().contains(n) == l.read.contains(n));
    }
    assert forall|n: Text| after.known.contains_key(n) implies (#[trigger] after.known[n]).stored
        == doubled(n) || own(after.known[n].stored) && !sort_column(after.known[n].stored) by {
        assert(stored(after, n) == after.known[n].stored);
        lemma_stored_kinds(cols, n);
    }
    assert forall|a: Text, b: Text| #[trigger]
        stored(after, a) == #[trigger] stored(after, b) implies a == b by {
        lemma_stored_kinds(cols, a);
        lemma_stored_kinds(cols, b);
        lemma_doubled_one(a, b);
    }
    assert forall|n: Text| #[trigger] known_to(after, n) && !is_hidden(l, n) implies {
        let meant = joined_columns(cols, l.index, l.on);
        ||| named_type(meant, n) == named_type(after, n) && said_single(meant, n) == said_single(
            after,
            n,
        )
        ||| l.read.contains(n) && named_type(after, n) is Unknown && !said_single(after, n)
    } by {
        assert(l.read.to_set().contains(n) == l.read.contains(n));
    }
}

// The premises are not empty ---------------------------------------------------------------
/// The premises of a join of the column `u` that reads `o`, of one index row and one row.
pub(super) open spec fn premises_meet(index: Text, mark: Text, e: Env, row: Record) -> bool {
    let l = Looked { index, on: seq!["u"@], read: seq!["o"@], mark };
    let cols = super::stages::closed(Map::empty());
    &&& is_named(l, cols)
    &&& is_answered(e, l)
    &&& is_index(e, l)
    &&& (e.references)(index).len() == 1
    &&& holds(row, "u"@)
    &&& unmarked(row)
    &&& lookup_row_ok(e, l, cols, row)
}

/// What a join asks of the engine, of the index and of a row can hold together: an index
/// with a row of the column of `ON`, a column that is read and that it lacks or has, and a row
/// of the input. The mapping of the index says only that it has the column of `ON`.
pub(super) proof fn lemma_lookup_premises_meet(index: Text, mark: Text)
    requires
        lookup_columns(index).contains("u"@),
        "$lookup."@.is_prefix_of(mark),
    ensures
        exists|e: Env, row: Record| #[trigger] premises_meet(index, mark, e, row),
{
    reveal_strlit("u");
    reveal_strlit("o");
    reveal_strlit("$lookup.");
    reveal_strlit("@timestamp");
    let l = Looked { index, on: seq!["u"@], read: seq!["o"@], mark };
    let cols = super::stages::closed(Map::empty());
    let row: Record = seq![("u"@, Value::Bool(true))];
    let nth: nat = if lookup_columns(index).contains("o"@) {
        0
    } else {
        1
    };
    let e = Env {
        references: |i: Text| seq![row],
        opened: |id: Text| opentide_semantics::env::Pick { nth, value: Value::Missing },
        ..arbitrary::<Env>()
    };
    reveal_with_fuel(place, 2);
    assert("u"@ != "o"@) by {
        assert("u"@[0] != "o"@[0]);
    }
    assert(doubled("u"@) == "u"@ && doubled("o"@) == "o"@);
    assert forall|name: Text| !mark.is_prefix_of(#[trigger] stored(cols, name)) by {
        let s = stored(cols, name);
        assert(s == doubled(name));
        if mark.is_prefix_of(s) {
            assert(mark.take(8) == "$lookup."@);
            assert(s[0] == mark[0] && s[1] == mark[1]);
            assert(mark[0] == '$' && mark[1] == 'l') by {
                assert(mark.take(8)[0] == mark[0] && mark.take(8)[1] == mark[1]);
            }
        }
    }
    assert(is_named(l, cols));
    assert(is_answered(e, l));
    assert(holds(row, "u"@));
    assert forall|c: Text| #[trigger] holds(row, c) implies c == "u"@ by {}
    assert(in_order(row) && flat_row(row));
    assert(is_index(e, l));
    assert forall|i: int| 0 <= i < row.len() implies !"$lookup."@.is_prefix_of(
        (#[trigger] row[i]).0,
    ) by {
        lemma_mark_begins("u"@);
    }
    lemma_unnamed_unmarked(row);
    assert(lookup_row_ok(e, l, cols, row));
    assert(premises_meet(index, mark, e, row));
}

} // verus!
