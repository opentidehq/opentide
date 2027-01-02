//! What a query gives: the rows of its commands, with the columns under the query's own names,
//! and the boxes of its `SET`s.
//!
//! Verus: proved in #5242
//!
//! A module keeps some columns under names of its own (`$time` is the event's `@timestamp`), and
//! [`Lower::named_result`] gives each that the query knows its own name again. The rows that
//! come of it read as those before ([`lemma_named_gives`]), so the theorem of a whole query
//! (`whole`) holds of what [`lower`](super::lower) hands out.
//!
//! What a `SET` changes is the engine's to say: [`Lower::settings`] asks it of the text of
//! each, over the plan of the commands. [`query`](super::stages::query) has the engine answer
//! the whole text there.

use opentide_core::ByteSpan;
#[cfg(verus_keep_ghost)]
use opentide_esql::reading::Query;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Stop, Table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::Json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, one, value_at};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Context;
#[cfg(verus_keep_ghost)]
use super::chained_proof::lemma_some_order;
#[cfg(verus_keep_ghost)]
use super::columns_proof::{
    Moves, apart, cols_stand, flat_row, known_to, lemma_doubled_one, lemma_flat_reads,
    lemma_gives_moved, lemma_map_read, lemma_map_remakes, lemma_moved_at, lemma_one_one,
    lemma_same_keys, lemma_sort_own, lemma_stored_kinds, lemma_tidy_remade, lemma_unmarked_names,
    lemma_unsorted_at, map_read, marked, moved_row, named_turns, no_names, no_other, own_column,
    row_maker, row_moves, seen, sets_say, standing, stands_for, texts_in, tidy, tidy_row, unmarked,
};
use super::expr::Lower;
#[cfg(verus_keep_ghost)]
use super::fits::{cols_of, named_type, said_single, singles_hold};
#[cfg(verus_keep_ghost)]
use super::meaning::{Columns, read};
#[cfg(verus_keep_ghost)]
use super::others::asks_whole;
#[cfg(verus_keep_ghost)]
use super::sorted::last_cut;
#[cfg(verus_keep_ghost)]
use super::sorted_proof::{Turns, allowed, in_turn, lemma_gives_weaker, turned, unsorted};
#[cfg(verus_keep_ghost)]
use super::staged::{How, gives, gives_so, is_read, then};
#[cfg(verus_keep_ghost)]
use super::stages::{Flow, asked, series_stats};
#[cfg(verus_keep_ghost)]
use super::value::doubled;
use super::value::stored;
#[cfg(verus_keep_ghost)]
use super::whole::whole_says;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Plan, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, module_says, says_plan, says_term};
use crate::words::BoxRows;

verus! {

/// The tree of a text, where the parser reads it: none where it has no query.
pub uninterp spec fn tree_of(source: Text) -> Option<Option<Query>>;

/// What the lowering of a query was, step by step.
#[cfg(verus_keep_ghost)]
pub ghost struct Drafted<'q> {
    /// Where it starts.
    pub first: Lower<'q>,
    /// Where it is after the commands.
    pub now: Lower<'q>,
    /// The plan of the commands.
    pub rows: Json,
    /// The same with the columns under the query's own names.
    pub named: Json,
    /// The same with each `SET` asked of: the plan of the module.
    pub node: Json,
}

/// Whether the lowering of a query starts so: with no column, and with no cut that is greater
/// than the one at the end of the query.
pub open(super) spec fn starts_query(
    first: Lower<'_>,
    source: Text,
    context: Context,
    of: Query,
) -> bool {
    &&& first.text@ == source
    &&& first.names@ == of.names@
    &&& first.env.columns.0@.len() == 0
    &&& !first.env.open
    &&& !first.env.clock
    &&& !first.env.series
    &&& first.aggs is None
    &&& first.carried@.len() == 0
    &&& first.s.named().len() == 0
    &&& first.last_cut <= last_cut(context, of.is_limited, series_stats(of.main.steps@))
}

/// Whether a module is that of a query: its plan is that of the commands, as
/// [`whole_says`](super::whole::whole_says) has it, under the query's own names, with each `SET`
/// asked of the engine. What its rows are is
/// [`lemma_query_meant`](super::whole::lemma_query_meant).
pub open(super) spec fn says_query(
    m: means::Module,
    source: Text,
    context: Context,
    of: Query,
    d: Drafted<'_>,
) -> bool {
    &&& starts_query(d.first, source, context, of)
    &&& whole_says(d.first, of, context, d.now, d.rows)
    &&& names_own(cols_of(d.now.env), d.rows, d.named)
    &&& sets_all(source, d.named, of.settings@, d.node)
    &&& module_says(m, d.now.s.named().push(("main"@, d.node)))
    &&& m.once == d.now.s.alone().to_set()
    &&& m.tokenizers == d.now.s.cuts()
}

/// The columns under the query's own names.
pub(super) open spec fn own_named(cols: Columns) -> Columns {
    Columns { known: Map::new(cols.known.dom(), |name: Text| own_column(cols, name)), ..cols }
}

/// Whether one column that the query knows is set from where the module keeps it.
pub(super) open spec fn is_owned(cols: Columns, one: (Text, Text)) -> bool {
    exists|name: Text| #[trigger]
        cols.known.contains_key(name) && super::meaning::stored(cols, name) != doubled(name) && one
            == (doubled(name), super::meaning::stored(cols, name))
}

/// Whether these are all the columns that the module keeps under other names.
pub(super) open spec fn owns(cols: Columns, set: Moves) -> bool {
    &&& forall|k: int| 0 <= k < set.len() ==> is_owned(cols, #[trigger] set[k])
    &&& forall|name: Text| #[trigger]
        cols.known.contains_key(name) && super::meaning::stored(cols, name) != doubled(name)
            ==> set.contains((doubled(name), super::meaning::stored(cols, name)))
}

/// Whether a plan is another with each known column under the query's own name.
pub(super) open spec fn names_own(cols: Columns, input: Json, node: Json) -> bool {
    ||| node == input && owns(cols, Seq::empty())
    ||| exists|of: Seq<(String, Term)>, set: Moves| #[trigger]
        sets_say(of, set) && owns(cols, set) && is_node(
            node,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(of))],
        )
}

/// The step that changes no row.
pub(super) open spec fn same_flow() -> spec_fn(Flow, Flow) -> bool {
    |before: Flow, after: Flow| after == before
}

/// What a row that has its columns under the query's own names has under each.
proof fn lemma_owned_at(cols: Columns, set: Moves, row: Record, name: Text)
    requires
        owns(cols, set),
        tidy_row(cols, row),
        apart(cols),
        apart(own_named(cols)),
    ensures
        ({
            let made = moved_row(set, None, no_names(), row);
            let after = own_named(cols);
            &&& flat_row(made)
            &&& known_to(after, name) == known_to(cols, name)
            &&& one(value_at(made, super::meaning::stored(after, name))) == one(
                value_at(row, super::meaning::stored(cols, name)),
            )
            &&& (!known_to(after, name) || super::meaning::stored(after, name) != doubled(name))
                ==> value_at(made, doubled(name)) is Missing
        }),
{
    let after = own_named(cols);
    let s = super::meaning::stored(after, name);
    let from = super::meaning::stored(cols, name);
    lemma_moved_at(set, None, no_names(), row, s);
    lemma_moved_at(set, None, no_names(), row, doubled(name));
    lemma_stored_kinds(cols, name);
    lemma_stored_kinds(after, name);
    assert forall|k: int|
        0 <= k < set.len() && (#[trigger] set[k]).0 == doubled(name) implies set[k] == (
        doubled(name),
        from,
    ) && cols.known.contains_key(name) && from != doubled(name) by {
        assert(is_owned(cols, set[k]));
        let other = choose|other: Text| #[trigger]
            cols.known.contains_key(other) && super::meaning::stored(cols, other) != doubled(other)
                && set[k] == (doubled(other), super::meaning::stored(cols, other));
        lemma_doubled_one(name, other);
    }
    if cols.known.contains_key(name) {
        assert(s == doubled(name));
        if from != doubled(name) {
            let k = set.index_of((doubled(name), from));
            assert(set[k].0 == doubled(name));
            lemma_one_one(value_at(row, from));
        }
    } else {
        assert(s == from);
        if s != doubled(name) {
            assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != s by {
                assert(is_owned(cols, set[k]));
                let other = choose|other: Text| #[trigger]
                    cols.known.contains_key(other) && super::meaning::stored(cols, other)
                        != doubled(other) && set[k] == (
                        doubled(other),
                        super::meaning::stored(cols, other),
                    );
                lemma_sort_own(s);
                lemma_time_own(other);
            }
        }
    }
}

/// The name of the event's time is that of no column of a query.
proof fn lemma_time_own(name: Text)
    ensures
        doubled(name) != "$time"@,
{
    reveal_strlit("$time");
    if doubled(name) == "$time"@ {
        assert(doubled(name)[1] == '$' || doubled(name)[0] != '$');
    }
}

/// Such a row reads as the row before.
#[verifier::spinoff_prover]
proof fn lemma_owned_row(h: How, by: Turns, cols: Columns, set: Moves, row: Record)
    requires
        owns(cols, set),
        named_turns(by),
        apart(cols),
        apart(own_named(cols)),
    ensures
        row_moves(
            h.t,
            by,
            cols,
            cols,
            own_named(cols),
            super::columns_proof::same_row(),
            row_maker(set, None, no_names()),
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(own_named(cols), moved_row(set, None, no_names(), row)),
{
    let after = own_named(cols);
    if tidy_row(cols, row) {
        let made = moved_row(set, None, no_names(), row);
        lemma_owned_at(cols, set, row, Seq::empty());
        assert(no_other(after, made)) by {
            assert forall|name: Text|
                !known_to(after, name) || super::meaning::stored(after, name) != doubled(
                    name,
                ) implies value_at(made, #[trigger] doubled(name)) is Missing by {
                lemma_owned_at(cols, set, row, name);
            }
        }
        assert(unmarked(made)) by {
            lemma_unmarked_names();
            assert forall|c: Text| marked(c) implies #[trigger] value_at(made, c) is Missing by {
                lemma_moved_at(set, None, no_names(), row, c);
                assert forall|k: int| 0 <= k < set.len() implies (#[trigger] set[k]).0 != c by {
                    assert(is_owned(cols, set[k]));
                }
            }
        }
        assert forall|k: int| 0 <= k < by.len() implies value_at(made, (#[trigger] by[k]).0)
            == value_at(row, by[k].0) by {
            let s = by[k].0;
            lemma_sort_own(s);
            lemma_moved_at(set, None, no_names(), row, s);
            assert forall|m: int| 0 <= m < set.len() implies (#[trigger] set[m]).0 != s by {
                assert(is_owned(cols, set[m]));
            }
        }
        lemma_same_keys(by, made, row);
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(cols, unsorted(row), name) == seen(
                after,
                unsorted(made),
                name,
            ) || !known_to(after, name) && value_at(unsorted(made), doubled(name)) is Missing by {
            lemma_owned_at(cols, set, row, name);
            lemma_stored_kinds(cols, name);
            lemma_stored_kinds(after, name);
            lemma_sort_own(super::meaning::stored(cols, name));
            lemma_sort_own(super::meaning::stored(after, name));
            lemma_sort_own(doubled(name));
            lemma_unsorted_at(row, super::meaning::stored(cols, name));
            lemma_unsorted_at(made, super::meaning::stored(after, name));
            lemma_unsorted_at(made, doubled(name));
        }
        if singles_hold(asked(h.t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(h.t, after, made),
                name,
            ) is List) by {
                lemma_owned_at(cols, set, row, name);
                assert(said_single(cols, name));
                assert(!(read(asked(h.t, cols, row), name) is List));
                lemma_flat_reads(made, super::meaning::stored(after, name));
                lemma_flat_reads(row, super::meaning::stored(cols, name));
            }
        }
    }
}

/// The plan with its columns under the query's own names gives the rows of the plan, in the
/// same orders: each reads as it did.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_named_gives(
    cols: Columns,
    input: Json,
    node: Json,
    h: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
)
    requires
        names_own(cols, input, node),
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        named_turns(by),
    ensures
        gives(node, h, own_named(cols), series, turned(by, then(may, standing(same_flow())))),
        tidy(node, h, own_named(cols)),
{
    hide(row_moves);
    hide(tidy_row);
    let after = own_named(cols);
    assert(apart(cols)) by {
        reveal(tidy);
    }
    assert(apart(after)) by {
        assert forall|a: Text, b: Text| #[trigger]
            super::meaning::stored(after, a) == #[trigger] super::meaning::stored(
                after,
                b,
            ) implies a == b by {
            lemma_doubled_one(a, b);
            lemma_time_own(a);
            lemma_time_own(b);
        }
    }
    assert(cols_stand(cols, after)) by {
        assert forall|name: Text| #[trigger] known_to(after, name) implies named_type(cols, name)
            == named_type(after, name) && said_single(cols, name) == said_single(after, name) by {}
    }
    if node == input && owns(cols, Seq::empty()) {
        let none: Moves = Seq::empty();
        super::columns_proof::lemma_same_remakes(input, h);
        let made = super::columns_proof::same_row();
        assert forall|row: Record| #[trigger]
            row_moves(h.t, by, cols, cols, after, super::columns_proof::same_row(), made, row) by {
            lemma_same_named(h, by, cols, row);
        }
        assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
            after,
            made(row),
        ) by {
            lemma_same_named(h, by, cols, row);
        }
        lemma_tidy_remade(input, node, made, h, cols, after);
        assert forall|rows: Table| #[trigger]
            same_flow()(
                Flow { cols, rows, series },
                Flow {
                    cols,
                    rows: super::columns_proof::each_meant(super::columns_proof::same_row(), rows),
                    series,
                },
            ) by {
            assert(super::columns_proof::each_meant(super::columns_proof::same_row(), rows)
                =~= rows);
        }
        super::columns_proof::lemma_gives_remade(
            input,
            node,
            made,
            h,
            cols,
            cols,
            after,
            series,
            by,
            super::columns_proof::same_row(),
            same_flow(),
            may,
        );
    } else {
        let (of, set) = choose|of: Seq<(String, Term)>, set: Moves| #[trigger]
            sets_say(of, set) && owns(cols, set) && is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(of))],
            );
        let made = row_maker(set, None, no_names());
        lemma_map_members(node, input, of);
        let none: Seq<String> = Seq::empty();
        assert(texts_in(none) =~= Seq::empty());
        assert forall|p: means::Plan| #[trigger] says_plan(node, p) implies map_read(
            p,
            input,
            set,
            None,
            no_names(),
        ) by {
            lemma_map_read(node, input, of, set, None, (none, none), p);
        }
        lemma_map_remakes(input, node, h, set, None, no_names());
        assert forall|row: Record| #[trigger]
            row_moves(h.t, by, cols, cols, after, super::columns_proof::same_row(), made, row) by {
            lemma_owned_row(h, by, cols, set, row);
        }
        assert forall|row: Record| #[trigger] tidy_row(cols, row) implies tidy_row(
            after,
            made(row),
        ) by {
            lemma_owned_row(h, by, cols, set, row);
        }
        lemma_tidy_remade(input, node, made, h, cols, after);
        assert forall|rows: Table| #[trigger]
            same_flow()(
                Flow { cols, rows, series },
                Flow {
                    cols,
                    rows: super::columns_proof::each_meant(super::columns_proof::same_row(), rows),
                    series,
                },
            ) by {
            assert(super::columns_proof::each_meant(super::columns_proof::same_row(), rows)
                =~= rows);
        }
        lemma_gives_moved(
            input,
            node,
            set,
            None,
            no_names(),
            h,
            cols,
            cols,
            after,
            series,
            by,
            super::columns_proof::same_row(),
            same_flow(),
            may,
        );
    }
}

/// The rows that a module gives of such a plan, in every order that `by` allows, stand for rows
/// that `may` come.
pub(super) proof fn lemma_named_rows(
    cols: Columns,
    input: Json,
    node: Json,
    h: How,
    series: bool,
    by: Turns,
    may: spec_fn(Flow) -> bool,
    p: means::Plan,
    w: World,
    at: Scope,
) -> (rows: Table)
    requires
        names_own(cols, input, node),
        gives(input, h, cols, series, turned(by, may)),
        tidy(input, h, cols),
        named_turns(by),
        says_plan(node, p),
        is_read(h, w),
    ensures
        table(w, p, at) == Ok::<Table, Stop>(rows),
        exists|found: Seq<int>| #[trigger] allowed(by, rows, found),
        forall|found: Seq<int>| #[trigger]
            allowed(by, rows, found) ==> is_named_of(
                cols,
                series,
                may,
                Flow { cols: own_named(cols), rows: in_turn(rows, found), series },
            ),
{
    hide(names_own);
    hide(own_named);
    hide(stands_for);
    hide(named_turns);
    let done = |f: Flow| may(f) && f.cols == cols && f.series == series;
    assert forall|f: Flow|
        f.cols == cols && f.series == series && turned(by, may)(f) implies #[trigger] turned(
        by,
        done,
    )(f) by {
        assert forall|found: Seq<int>| #[trigger] allowed(by, f.rows, found) implies done(
            Flow { rows: in_turn(f.rows, found), ..f },
        ) by {}
    }
    lemma_gives_weaker(input, h, cols, series, turned(by, may), turned(by, done));
    lemma_named_gives(cols, input, node, h, series, by, done);
    let own = own_named(cols);
    let shown = turned(by, then(done, standing(same_flow())));
    assert(gives_so(p, h, w, at, own, series, shown)) by {
        reveal(gives);
    }
    let rows = table(w, p, at)->Ok_0;
    let some = lemma_some_order(by, rows);
    assert forall|found: Seq<int>| #[trigger] allowed(by, rows, found) implies is_named_of(
        cols,
        series,
        may,
        Flow { cols: own, rows: in_turn(rows, found), series },
    ) by {
        let f = Flow { cols: own, rows, series };
        assert(shown(f));
        assert(allowed(by, f.rows, found));
        let got = Flow { rows: in_turn(f.rows, found), ..f };
        assert(then(done, standing(same_flow()))(got));
        let last = choose|last: Flow| #[trigger] done(last) && standing(same_flow())(last, got);
        assert(stands_for(last, got));
    }
    rows
}

/// Whether rows stand for some that may come, which have these columns.
pub(super) open spec fn is_named_of(
    cols: Columns,
    series: bool,
    may: spec_fn(Flow) -> bool,
    got: Flow,
) -> bool {
    exists|last: Flow| #[trigger]
        may(last) && last.cols == cols && last.series == series && stands_for(last, got)
}

/// Where each column has its own name already, a row stays as it is.
proof fn lemma_same_named(h: How, by: Turns, cols: Columns, row: Record)
    requires
        owns(cols, Seq::empty()),
        named_turns(by),
    ensures
        row_moves(
            h.t,
            by,
            cols,
            cols,
            own_named(cols),
            super::columns_proof::same_row(),
            super::columns_proof::same_row(),
            row,
        ),
        tidy_row(cols, row) ==> tidy_row(own_named(cols), row),
{
    let after = own_named(cols);
    assert forall|name: Text| #[trigger]
        super::meaning::stored(after, name) == super::meaning::stored(cols, name) by {}
    if tidy_row(cols, row) {
        assert forall|name: Text|
            !known_to(after, name) || super::meaning::stored(after, name) != doubled(
                name,
            ) implies value_at(row, #[trigger] doubled(name)) is Missing by {
            assert(super::meaning::stored(after, name) == super::meaning::stored(cols, name));
        }
        assert forall|name: Text| #[trigger]
            known_to(after, name) && seen(cols, unsorted(row), name) == seen(
                after,
                unsorted(row),
                name,
            ) || !known_to(after, name) && value_at(unsorted(row), doubled(name)) is Missing by {
            lemma_sort_own(doubled(name));
            lemma_unsorted_at(row, doubled(name));
            assert(super::meaning::stored(after, name) == super::meaning::stored(cols, name));
        }
        if singles_hold(asked(h.t, cols, row)) {
            assert forall|name: Text| said_single(after, name) implies !(#[trigger] read(
                asked(h.t, after, row),
                name,
            ) is List) by {
                assert(said_single(cols, name));
                assert(!(read(asked(h.t, cols, row), name) is List));
                assert(super::meaning::stored(after, name) == super::meaning::stored(cols, name));
            }
        }
    }
}

/// What stands under the names of such a `map`.
proof fn lemma_map_members(node: Json, input: Json, of: Seq<(String, Term)>)
    requires
        is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(of))]),
    ensures
        get(node, "node"@) == Some(Json::Str("map"@)),
        get(node, "input"@) == Some(input),
        get(node, "set"@) == Some(each_pair(of)),
        get(node, "keep"@) is None,
        get(node, "keep_like"@) is None,
        get(node, "drop"@) is None,
        get(node, "drop_like"@) is None,
{
    letters!["node" "input" "set" "keep" "keep_like" "drop" "drop_like"];
    assert("node"@.len() == 4 && "input"@.len() == 5 && "set"@.len() == 3 && "keep"@.len() == 4
        && "keep_like"@.len() == 9 && "drop"@.len() == 4 && "drop_like"@.len() == 9);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    reveal_with_fuel(member, 5);
    let all = seq![("node"@, Json::Str("map"@))] + seq![("input"@, input), ("set"@, each_pair(of))];
    assert(all.len() == 3);
    assert(all.drop_last() =~= seq![("node"@, Json::Str("map"@)), ("input"@, input)]);
    assert(all.drop_last().drop_last() =~= seq![("node"@, Json::Str("map"@))]);
    assert(all.drop_last().drop_last().drop_last() =~= Seq::<(Text, Json)>::empty());
}

/// Whether a plan asks the engine of one setting over another.
pub(super) open spec fn asks_set(text: Text, input: Json, of: ByteSpan, node: Json) -> bool {
    asks_whole(text, input, "set"@, seq![of], BoxRows::Any, node)
}

/// Whether a plan asks the engine, over another, of each of some settings in turn.
pub(super) open spec fn sets_all(text: Text, input: Json, of: Seq<ByteSpan>, node: Json) -> bool
    decreases of.len(),
{
    if of.len() == 0 {
        node == input
    } else {
        exists|mid: Json| #[trigger]
            asks_set(text, mid, of.last(), node) && sets_all(text, input, of.drop_last(), mid)
    }
}

/// One more setting is asked of over those before it.
proof fn lemma_sets_more(text: Text, input: Json, of: Seq<ByteSpan>, i: int, mid: Json, node: Json)
    requires
        0 <= i < of.len(),
        sets_all(text, input, of.take(i), mid),
        asks_whole(text, mid, "set"@, seq![of[i]], BoxRows::Any, node),
    ensures
        sets_all(text, input, of.take(i + 1), node),
{
    hide(asks_whole);
    let now = of.take(i + 1);
    assert(now.drop_last() =~= of.take(i));
    assert(now.last() == of[i]);
    assert(asks_set(text, mid, now.last(), node));
    assert(sets_all(text, input, now.drop_last(), mid));
}

/// Some moves in another order are still all of them.
proof fn lemma_owns_ordered(
    cols: Columns,
    of: Seq<(String, Term)>,
    set: Moves,
    r: Seq<(String, Term)>,
) -> (made: Moves)
    requires
        sets_say(of, set),
        owns(cols, set),
        r.len() == of.len(),
        forall|one: (String, Term)| #[trigger] r.contains(one) <==> of.contains(one),
    ensures
        sets_say(r, made),
        owns(cols, made),
{
    let from = |k: int| choose|i: int| 0 <= i < of.len() && #[trigger] of[i] == r[k];
    let made = Seq::new(r.len(), |k: int| set[from(k)]);
    assert forall|k: int| 0 <= k < r.len() implies 0 <= #[trigger] from(k) < of.len() && of[from(k)]
        == r[k] by {
        assert(r.contains(r[k]));
        assert(of.contains(r[k]));
        let i = of.index_of(r[k]);
        assert(of[i] == r[k]);
    }
    assert forall|k: int| #![trigger r[k]] 0 <= k < made.len() implies r[k].0@ == made[k].0 && (
    forall|x: means::Term| #[trigger]
        says_term(r[k].1.formal(), x) ==> x == means::Term::Field(made[k].1, None)) by {
        assert(0 <= from(k) < of.len() && of[from(k)] == r[k]);
    }
    assert forall|k: int| 0 <= k < made.len() implies is_owned(cols, #[trigger] made[k]) by {
        assert(0 <= from(k) < of.len());
    }
    assert forall|name: Text| #[trigger]
        cols.known.contains_key(name) && super::meaning::stored(cols, name) != doubled(
            name,
        ) implies made.contains((doubled(name), super::meaning::stored(cols, name))) by {
        let i = set.index_of((doubled(name), super::meaning::stored(cols, name)));
        assert(of[i].0@ == doubled(name));
        assert(of.contains(of[i]));
        assert(r.contains(of[i]));
        let k = r.index_of(of[i]);
        assert(r[k].0@ == made[k].0);
        assert(is_owned(cols, made[k]));
        let other = choose|other: Text| #[trigger]
            cols.known.contains_key(other) && super::meaning::stored(cols, other) != doubled(other)
                && made[k] == (doubled(other), super::meaning::stored(cols, other));
        lemma_doubled_one(name, other);
        assert(made[k] == (doubled(name), super::meaning::stored(cols, name)));
    }
    made
}

} // verus!

/// Some columns in the order of their names: in which order a module lists them says nothing.
// unproved(library): vstd has no specification of `sort_unstable_by`
#[verus_verify(external_body)]
#[verus_spec(r =>
    ensures
        r@.len() == of@.len(),
        forall|one: (String, Term)| #[trigger] r@.contains(one) <==> of@.contains(one),
)]
fn by_name(mut of: Vec<(String, Term)>) -> Vec<(String, Term)> {
    of.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    of
}

#[verus_verify]
impl Lower<'_> {
    /// The plan with each column that the query knows under the query's own name.
    #[verus_spec(r =>
        ensures
            names_own(cols_of(self.env), main.formal(), r.formal()),
    )]
    pub(super) fn named_result(&self, main: Plan) -> Plan {
        let mut shown: Vec<(String, Term)> = Vec::new();
        proof_decl! {
            let ghost cols = cols_of(self.env);
            let ghost mut set: Moves = Seq::empty();
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.env.columns.0@.len(),
                cols == cols_of(self.env),
                sets_say(shown@, set),
                forall|k: int| 0 <= k < set.len() ==> is_owned(cols, #[trigger] set[k]),
                forall|j: int| #![trigger self.env.columns.0@[j]] 0 <= j < i && super::meaning::stored(cols, self.env.columns.0@[j].0@)
                    != doubled(self.env.columns.0@[j].0@) ==> set.contains(
                        (doubled(self.env.columns.0@[j].0@), super::meaning::stored(cols, self.env.columns.0@[j].0@))),
            decreases self.env.columns.0@.len() - i,
        ))]
        while i < self.env.columns.0.len() {
            let name = self.env.columns.0[i].0.as_str();
            let column = self.env.column(name);
            let own = stored(name);
            proof_decl! {
                let ghost had = set;
                let ghost one = (doubled(name@), super::meaning::stored(cols, name@));
            }
            if column.stored.as_str() != own.as_str() {
                shown.push((own, Term::field(&column.stored, None)));
                proof! {
                    set = had.push(one);
                    super::columns::lemma_listed_known(self.env.columns.0@, i as int);
                    assert(cols.known.contains_key(name@));
                    assert(is_owned(cols, one));
                    assert(set[had.len() as int] == one);
                }
            }
            proof! {
                assert forall|x: (Text, Text)| #[trigger] had.contains(x) implies set.contains(x) by {
                    let k = had.index_of(x);
                    assert(set[k] == x);
                }
            }
            i += 1;
        }
        proof! {
            assert forall|name: Text| #[trigger]
                cols.known.contains_key(name) && super::meaning::stored(cols, name) != doubled(name)
                    implies set.contains((doubled(name), super::meaning::stored(cols, name))) by {
                super::columns::lemma_has_place(self.env.columns.0@, name);
            }
            assert(owns(cols, set));
        }
        if shown.is_empty() {
            proof! { assert(set =~= Seq::empty()); }
            return main;
        }
        proof_decl! { let ghost listed = shown@; }
        let shown = by_name(shown);
        proof! {
            let made = lemma_owns_ordered(cols, listed, set, shown@);
            assert(sets_say(shown@, made));
        }
        main.map(shown)
    }

    /// A setting changes what the whole query means: the engine is asked of each, by its text.
    #[verus_spec(r =>
        ensures
            final(self).s == old(self).s,
            final(self).env == old(self).env,
            sets_all(old(self).text@, main.formal(), of@, r.formal()),
    )]
    pub(super) fn settings(&mut self, main: Plan, of: &[ByteSpan]) -> Plan {
        proof_decl! {
            let ghost input = main.formal();
            let ghost text = self.text@;
            let ghost start = *self;
        }
        let mut made = main;
        let mut i = 0;
        proof! { assert(of@.take(0) =~= Seq::<ByteSpan>::empty()); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= of@.len(),
                self.text@ == text,
                self.s == start.s,
                self.env == start.env,
                sets_all(text, input, of@.take(i as int), made.formal()),
            decreases of@.len() - i,
        ))]
        while i < of.len() {
            proof_decl! { let ghost mid = made.formal(); }
            let at = of[i];
            let part = [at];
            made = self.whole_boxed(made, at, "set", &part, BoxRows::Any);
            proof! { assert(part@ =~= seq![at]); }
            proof! {
                lemma_sets_more(text, input, of@, i as int, mid, made.formal());
            }
            i += 1;
        }
        proof! { assert(of@.take(i as int) =~= of@); }
        made
    }
}
