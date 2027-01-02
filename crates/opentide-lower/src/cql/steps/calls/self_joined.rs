//! `selfJoin()`.
//!
//! "Collates data from events that share a key": the events of the keys that meet every
//! clause, as `selfJoinFilter()` keeps them ([`by_clauses`](Lowerer::by_clauses)), are
//! "passed into the GroupBy()", which "uses either collect() or selectLast()"
//! (functions-selfjoin): one `group` by the fields of the key, with an aggregate for each
//! field that `collect` or `select` names and `limit` keys at most. `collect()` lists the
//! texts under a scratch column, which a `map` puts together. `postfilter` asks to "re-run
//! the and of the where clauses after collating results": the filters of each clause, over
//! the rows and their columns.
//!
//! What is proved: the nodes give what
//! [`self_join_says`](super::super::super::stages::read::joins::self_join_says) says. A
//! call is left to `join_entry`'s other forms where a clause is no pipeline of filters or
//! there are more than 16, a field of the key or a named field holds a number, is named
//! twice, is `_count` or is both, or an earlier stage set `@timestamp` before `select`.
// A glob: the imports of `calls` are those of the ghost build too, which clippy does not see.
use super::super::super::DEPTH;
use super::latest::events_by_time;
#[cfg(verus_keep_ghost)]
use super::lists::COLLECTED_MOST;
use super::lists::each_once_named;
#[allow(clippy::wildcard_imports)]
use super::*;
use crate::cql::steps::written::{each_once, given, names_written, switched, text_written};
use crate::esql::value::stored;
use crate::form::{Aggregate, From, Keys, Limit, Plan, Predicate, Term};
use crate::placed;
use crate::words::{MissingKey, OnEmpty, PastGroups};

use super::super::folds::grouped_columns;
use super::groups::groups_written;

#[cfg(verus_keep_ghost)]
use super::super::super::asks::true_there;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general::{general_node, general_row};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_mapped::{
    lemma_general_at, lemma_general_holds, lemma_general_mapped_flows, remade, said_all,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_meant::{answers, as_many, lemma_general_flows};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::general_rows::{
    gives_row, gives_these, grouped_to, lemma_answers,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::groups::{can_group, text_said};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::aggregates::members::says_in;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::an_order;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::chain::{closed, lemma_behind_closed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::columns::lemma_columns_apart;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::filters::lemma_filtered;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds::Said;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{lemma_put_together, says_texts, texts_listed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_collect::{put_together, says_collected};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_list::{Worth, columns_named, said_by, typed};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::folds_noughts::set_names;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::layouts::{lemma_sets_in, sets_in};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::self_joins::{
    all_keyed, keeping, key_reading, lemma_behind_both, lemma_collated, lemma_group_by_grouped,
};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sets::lemma_as_flows;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::sieves::Test;
#[cfg(verus_keep_ghost)]
use super::super::super::flow::ways::{by_keys, columns, lemma_by_keys};
#[cfg(verus_keep_ghost)]
use super::super::super::flow::{May, Shape, Stage, all_alike, behind, flows, sits, worth_there};
#[cfg(verus_keep_ghost)]
use super::super::super::meaning::{Layout, args_of, argument, column_of, items_of};
#[cfg(verus_keep_ghost)]
use super::super::super::names::texts_of;
#[cfg(verus_keep_ghost)]
use super::super::super::read::known_number;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::aggregates;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::joins::self_join_keys;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::number_in;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::aggregates::{Reading, alone, as_function, gathered};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::calls::{composed, is_box, then};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{items_given, names_given, switch};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::columns::{of_parameters, once_each, rows_asked};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::filters::passing;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::inner;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::number_given;
#[cfg(verus_keep_ghost)]
use super::super::super::stages::read::joins::{
    braced, braced_given, inners, join_means, kept_by, key_rows, keys_filtered, lemma_self_join_of,
    piped, self_join_says, self_joined,
};
#[cfg(verus_keep_ghost)]
use super::super::super::stages::{Event, Events};
#[cfg(verus_keep_ghost)]
use super::super::chain::staged;
#[cfg(verus_keep_ghost)]
use super::branches::lemma_same_test;
#[cfg(verus_keep_ghost)]
use super::self_filtered::{clauses_read, lemma_inner, stages_of};
#[cfg(verus_keep_ghost)]
use super::self_filtered_lemmas::{clause_read, lemma_items_once, lemma_true_more, passes};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{each_pair, says_plan};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, has_all, lemma_table_less};
#[cfg(verus_keep_ghost)]
use opentide_cql::reading::Pipeline;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Text, Value, holds, value_at};

verus! {

/// The keys `selfJoin()` keeps unless told (functions-selfjoin).
const KEYS: u32 = 20_000;

/// What the column of each named field holds of the events of a key.
pub(super) open spec fn worths_of(kept: Seq<Text>, collect: bool) -> Seq<Worth> {
    kept.map_values(
        |f: Text|
            if collect {
                Worth::Collected(f, COLLECTED_MOST as nat, aggregates::separator_default())
            } else {
                Worth::Latest(f)
            },
    )
}

/// What the aggregate of each named field says.
pub(super) open spec fn said_for(kept: Seq<Text>, collect: bool) -> Seq<Said> {
    worths_of(kept, collect).map_values(|w: Worth| said_by(w))
}

/// The columns behind the grouping: the fields of the key, then the named ones, none
/// declared a number.
pub(super) open spec fn columns_behind(fields: Seq<Text>, kept: Seq<Text>) -> Layout {
    sets_in(gathered(), grouped_to(fields, kept, worths_of(kept, false)))
}

/// Setting columns leaves the names that stand for elements.
proof fn lemma_no_elements(to: Seq<(Text, bool)>)
    ensures
        sets_in(gathered(), to).elements == gathered().elements,
    decreases to.len(),
{
    reveal_with_fuel(sets_in, 1);
    if to.len() > 0 {
        lemma_no_elements(to.drop_last());
    }
}

/// The row that has what each aggregate gave is one that `collect()` or `selectLast()` gives.
proof fn lemma_keeping_gives(g: Ground, kept: Seq<Text>, collect: bool)
    requires
        kept.len() > 0,
        kept.no_duplicates(),
        forall|j: int| 0 <= j < kept.len() ==> (#[trigger] kept[j]).len() > 0,
    ensures
        gives_row(keeping(kept, collect), g, kept, worths_of(kept, collect)),
{
    let inner = keeping(kept, collect);
    let worths = worths_of(kept, collect);
    assert forall|read: Events, values: Seq<Value>, row: Event| #[trigger]
        gives_these(inner, g, kept, worths, read, values, row) by {
        if read.len() > 0 && values.len() == kept.len() && (forall|j: int|
            0 <= j < kept.len() ==> said_by(#[trigger] worths[j])(g.env, read, values[j])) && (
        forall|j: int| 0 <= j < kept.len() ==> row(#[trigger] kept[j]) == values[j]) && (forall|
            n: Text,
        |
            !kept.contains(n) ==> (#[trigger] row(n)) is Missing) {
            if collect {
                lemma_collect_gives(g, kept, read, values, row);
            } else {
                lemma_latest_gives(g, kept, read, values, row);
            }
        }
    }
}

proof fn lemma_collect_gives(
    g: Ground,
    kept: Seq<Text>,
    read: Events,
    values: Seq<Value>,
    row: Event,
)
    requires
        kept.len() > 0,
        read.len() > 0,
        values.len() == kept.len(),
        forall|j: int|
            0 <= j < kept.len() ==> said_by(#[trigger] worths_of(kept, true)[j])(
                g.env,
                read,
                values[j],
            ),
        forall|j: int| 0 <= j < kept.len() ==> row(#[trigger] kept[j]) == values[j],
        forall|n: Text| !kept.contains(n) ==> (#[trigger] row(n)) is Missing,
    ensures
        (keeping(kept, true).gives)(rows_asked(g), read, seq![row]),
{
    let q = rows_asked(g);
    let most = aggregates::collect_limit_default();
    let by = aggregates::separator_default();
    let texts = |j: int, of: Seq<Text>|
        aggregates::collected(read, kept[j], most, of) && values[j] == aggregates::together(of, by);
    assert forall|j: int| #![trigger kept[j]] 0 <= j < kept.len() implies exists|of: Seq<Text>|
     #[trigger]
        texts(j, of) by {
        assert(said_by(worths_of(kept, true)[j])(g.env, read, values[j]));
        assert(worths_of(kept, true)[j] == Worth::Collected(kept[j], COLLECTED_MOST as nat, by));
        let of = choose|of: Seq<Text>| #[trigger]
            aggregates::collected(read, kept[j], COLLECTED_MOST as nat, of) && values[j]
                == aggregates::together(of, by);
        assert(texts(j, of));
    }
    let all = Seq::new(kept.len(), |j: int| choose|of: Seq<Text>| #[trigger] texts(j, of));
    assert forall|j: int| 0 <= j < kept.len() implies texts(j, #[trigger] all[j]) by {
        assert(kept[j] == kept[j]);
    }
    assert(aggregates::collect_kept(read, kept, most, all)) by {
        assert forall|f: int| 0 <= f < kept.len() implies aggregates::collected(
            read,
            #[trigger] kept[f],
            most,
            all[f],
        ) by {
            assert(texts(f, all[f]));
        }
    }
    let after = seq![row];
    assert(after[0] == row);
    if forall|f: int| 0 <= f < all.len() ==> (#[trigger] all[f]).len() == 0 {
        assert(aggregates::bare(row)) by {
            assert forall|n: Text| !crate::cql::stages::there(#[trigger] row(n)) by {
                if kept.contains(n) {
                    let j = choose|j: int| 0 <= j < kept.len() && kept[j] == n;
                    assert(texts(j, all[j]));
                    assert(all[j].len() == 0);
                    assert(row(kept[j]) == values[j]);
                }
            }
        }
        assert(aggregates::gives_one(q, read, kept[0], Value::Missing, after));
    } else {
        assert forall|f: int| 0 <= f < kept.len() implies after[0](#[trigger] kept[f])
            == aggregates::together(all[f], by) by {
            assert(texts(f, all[f]));
        }
        assert forall|n: Text| !kept.contains(n) implies !crate::cql::stages::there(
            #[trigger] after[0](n),
        ) by {
            assert(row(n) is Missing);
        }
    }
    assert(aggregates::collect(q, read, kept, most, by, true, after));
}

proof fn lemma_latest_gives(
    g: Ground,
    kept: Seq<Text>,
    read: Events,
    values: Seq<Value>,
    row: Event,
)
    requires
        kept.len() > 0,
        read.len() > 0,
        values.len() == kept.len(),
        forall|j: int|
            0 <= j < kept.len() ==> said_by(#[trigger] worths_of(kept, false)[j])(
                g.env,
                read,
                values[j],
            ),
        forall|j: int| 0 <= j < kept.len() ==> row(#[trigger] kept[j]) == values[j],
        forall|n: Text| !kept.contains(n) ==> (#[trigger] row(n)) is Missing,
    ensures
        (keeping(kept, false).gives)(rows_asked(g), read, seq![row]),
{
    let q = rows_asked(g);
    let after = seq![row];
    assert(after[0] == row);
    let none = forall|f: int, k: int|
        0 <= f < kept.len() && 0 <= k < read.len() ==> !crate::cql::stages::there(
            (#[trigger] read[k])(#[trigger] kept[f]),
        );
    assert forall|i: int| 0 <= i < kept.len() implies {
        &&& (forall|k: int|
            0 <= k < read.len() ==> !crate::cql::stages::there((#[trigger] read[k])(kept[i])))
            ==> values[i] is Missing
        &&& !(forall|k: int|
            0 <= k < read.len() ==> !crate::cql::stages::there((#[trigger] read[k])(kept[i])))
            ==> exists|w: int| #[trigger]
            aggregates::latest_has(read, kept[i], w) && values[i] == read[w](kept[i])
    } by {
        assert(said_by(worths_of(kept, false)[i])(g.env, read, values[i]));
        assert(worths_of(kept, false)[i] == Worth::Latest(kept[i]));
    }
    if none {
        assert(aggregates::bare(row)) by {
            assert forall|n: Text| !crate::cql::stages::there(#[trigger] row(n)) by {
                if kept.contains(n) {
                    let i = choose|i: int| 0 <= i < kept.len() && kept[i] == n;
                    assert forall|k: int| 0 <= k < read.len() implies !crate::cql::stages::there(
                        (#[trigger] read[k])(kept[i]),
                    ) by {}
                    assert(row(kept[i]) == values[i]);
                }
            }
        }
        assert(aggregates::gives_one(q, read, kept[0], Value::Missing, after));
    } else {
        assert forall|n: Text| aggregates::last_value(read, kept, n, #[trigger] after[0](n)) by {
            if kept.contains(n) {
                let i = choose|i: int| 0 <= i < kept.len() && kept[i] == n;
                assert(row(kept[i]) == values[i]);
                if exists|k: int|
                    0 <= k < read.len() && crate::cql::stages::there((#[trigger] read[k])(n)) {
                    let k = choose|k: int|
                        0 <= k < read.len() && crate::cql::stages::there((#[trigger] read[k])(n));
                    assert(crate::cql::stages::there(read[k](kept[i])));
                    let w = choose|w: int| #[trigger]
                        aggregates::latest_has(read, kept[i], w) && values[i] == read[w](kept[i]);
                    assert(aggregates::latest_has(read, n, w) && after[0](n) == read[w](n));
                } else {
                    assert forall|k: int| 0 <= k < read.len() implies !crate::cql::stages::there(
                        (#[trigger] read[k])(kept[i]),
                    ) by {}
                }
            }
        }
    }
    assert(aggregates::select_last(q, read, kept, after));
}

/// The grouping's columns, and that the node's rows are those of the reading.
proof fn lemma_kept_answers(t: Shape, fields: Seq<Text>, kept: Seq<Text>, collect: bool)
    requires
        fields.len() > 0,
        kept.len() > 0,
        (fields + kept).no_duplicates(),
        forall|j: int| 0 <= j < fields.len() ==> (#[trigger] fields[j]).len() > 0,
        forall|j: int| 0 <= j < kept.len() ==> (#[trigger] kept[j]).len() > 0,
        t.cols == columns_behind(fields, kept),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        forall|g: Ground| #[trigger]
            answers(
                g,
                t,
                fields,
                kept,
                said_for(kept, collect),
                as_function(rows_asked(g), keeping(kept, collect)),
            ),
{
    let worths = worths_of(kept, collect);
    assert(grouped_to(fields, kept, worths) =~= grouped_to(fields, kept, worths_of(kept, false)));
    assert(kept.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < kept.len() && 0 <= b < kept.len() && a != b implies kept[a] != kept[b] by {
            let n = fields.len() as int;
            assert((fields + kept)[n + a] == kept[a] && (fields + kept)[n + b] == kept[b]);
        }
    }
    let both = fields + kept;
    assert(crate::cql::flow::folds_list::own_names(both)) by {
        assert forall|k: int| 0 <= k < both.len() implies (#[trigger] both[k]).len() > 0 by {
            if k < fields.len() {
                assert(both[k] == fields[k]);
            } else {
                assert(both[k] == kept[k - fields.len()]);
            }
        }
    }
    assert forall|j: int| 0 <= j < kept.len() implies crate::cql::flow::folds_list::sayable(
        #[trigger] worths[j],
        kept[j],
    ) by {}
    assert forall|g: Ground| #[trigger]
        answers(
            g,
            t,
            fields,
            kept,
            said_for(kept, collect),
            as_function(rows_asked(g), keeping(kept, collect)),
        ) by {
        lemma_keeping_gives(g, kept, collect);
        lemma_answers(g, t, fields, kept, worths, keeping(kept, collect));
    }
}

/// A `group` with a scratch column for each `collect()`, and the two `map`s over it, are a
/// flow of `groupBy()` with its functions.
#[verifier::spinoff_prover]
proof fn lemma_collects_flows(
    grouped: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    names_p: Names,
    s: Shape,
    may: May,
    t: Shape,
    fields: Seq<Text>,
    pairs: Seq<(String, Term)>,
    aggs: Seq<formal::Json>,
    scratch: Seq<Text>,
    kept: Seq<Text>,
    limit: formal::Json,
    most: u32,
    reading: Reading,
)
    requires
        general_node(grouped, input, each_pair(pairs), aggs, limit),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(grouped, p),
        is_node(mapped, "map"@, seq![("input"@, placed), ("set"@, each_pair(set))]),
        forall|p: means::Plan| #[trigger] says_plan(again, p) ==> says_plan(mapped, p),
        is_node(
            dropped,
            "map"@,
            seq![
                ("input"@, again),
                ("set"@, each_pair(Seq::empty())),
                ("drop"@, crate::made::each(drop)),
            ],
        ),
        flows(input, names_p, s, may),
        can_group(fields),
        most >= 1,
        pairs.len() == fields.len(),
        forall|f: int|
            0 <= f < fields.len() ==> (#[trigger] pairs[f]).0@ == column_of(fields[f])
                && worth_there(names_p, s.query, s.cols, pairs[f].1, text_said(fields[f])),
        kept.len() > 0,
        scratch.len() == kept.len(),
        aggs.len() == kept.len(),
        forall|k: int|
            0 <= k < aggs.len() ==> says_in(
                names_p,
                s,
                #[trigger] aggs[k],
                column_of(scratch[k]),
                says_texts(kept[k], COLLECTED_MOST as nat),
            ),
        limit == most.formal() || exists|who: crate::form::From| #[trigger]
            crate::made::nodes::by_whom(most.formal(), who) == limit,
        (fields + kept).no_duplicates(),
        (fields + scratch).no_duplicates(),
        forall|a: int, b: int|
            0 <= a < scratch.len() && 0 <= b < kept.len() ==> #[trigger] scratch[a]
                != #[trigger] kept[b],
        set.len() == kept.len(),
        forall|k: int| 0 <= k < set.len() ==> (#[trigger] set[k]).0@ == column_of(kept[k]),
        drop.len() == scratch.len(),
        forall|k: int| 0 <= k < drop.len() ==> (#[trigger] drop[k])@ == column_of(scratch[k]),
        forall|w: World, here: Scope, k: int|
            0 <= k < set.len() && holds(here.row, column_of(scratch[k]))
                ==> #[trigger] crate::told::worth(
                w,
                set[k].1,
                here,
                put_together(
                    value_at(here.row, column_of(scratch[k])),
                    aggregates::separator_default(),
                ),
            ),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground| #[trigger]
            answers(
                g,
                t,
                fields,
                kept,
                said_for(kept, true),
                as_function(rows_asked(g), keeping(kept, true)),
            ),
        forall|q: crate::cql::stages::Asked, before: Events, after: Events|
            aggregates::group_by(
                q,
                before,
                fields,
                as_function(q, keeping(kept, true)),
                most as nat,
                after,
            ) && as_many(before, fields, most as nat, after.len()) ==> #[trigger] (reading.gives)(
                q,
                before,
                after,
            ),
    ensures
        flows(dropped, names_p, t, behind(may, alone(reading))),
{
    hide(general_node);
    hide(answers);
    let by = aggregates::separator_default();
    let said: Seq<Said> = kept.map_values(|f: Text| says_texts(f, COLLECTED_MOST as nat));
    let final_said = said_for(kept, true);
    let gone = drop.map_values(|one: String| one@);
    let of = set_names(set);
    assert(of =~= columns_named(kept));
    assert(gone =~= columns_named(scratch));
    let vals = |e: Env, row: Record|
        Seq::new(kept.len(), |k: int| put_together(value_at(row, column_of(scratch[k])), by));
    let turned = |e: Env, got: Seq<Value>| Seq::new(kept.len(), |k: int| put_together(got[k], by));
    lemma_remade_all(fields, scratch, kept, vals, turned);
    assert forall|w: World, here: Scope, values: Seq<Value>, got: Seq<Value>, read: Events, i: int|
        #![trigger set[i], crate::told::worth(w, set[i].1, here, vals(w.env, here.row)[i]), said_all(said, w.env, read, got), general_row(fields, values, scratch, got)]
        values.len() == fields.len() && got.len() == scratch.len() && here.row == general_row(
            fields,
            values,
            scratch,
            got,
        ) && said_all(said, w.env, read, got) && 0 <= i < set.len() implies crate::told::worth(
        w,
        set[i].1,
        here,
        vals(w.env, here.row)[i],
    ) by {
        lemma_general_holds(fields, values, scratch, got, column_of(scratch[i]));
        assert(holds(here.row, column_of(scratch[i])));
    }
    assert forall|e: Env, read: Events, got: Seq<Value>|
        got.len() == scratch.len() && #[trigger] said_all(said, e, read, got) implies said_all(
        final_said,
        e,
        read,
        turned(e, got),
    ) by {
        assert forall|j: int| 0 <= j < final_said.len() implies (#[trigger] final_said[j])(
            e,
            read,
            turned(e, got)[j],
        ) by {
            assert(said[j](e, read, got[j]));
            let texts = choose|texts: Seq<Text>| #[trigger]
                aggregates::collected(read, kept[j], COLLECTED_MOST as nat, texts) && got[j]
                    == texts_listed(texts);
            lemma_put_together(texts, by);
            assert(final_said[j] == says_collected(kept[j], COLLECTED_MOST as nat, by));
            assert(aggregates::collected(read, kept[j], COLLECTED_MOST as nat, texts));
        }
    }
    assert forall|e: Env, row: Record| (#[trigger] vals(e, row)).len() == set.len() by {}
    lemma_general_mapped_flows(
        grouped,
        placed,
        mapped,
        again,
        dropped,
        input,
        set,
        drop,
        names_p,
        s,
        may,
        t,
        fields,
        pairs,
        aggs,
        scratch,
        said,
        kept,
        final_said,
        vals,
        turned,
        limit,
        most,
        keeping(kept, true),
        reading,
    );
}

/// The columns behind the two `map`s of several `collect()`s are made as they make them.
#[verifier::spinoff_prover]
proof fn lemma_remade_all(
    fields: Seq<Text>,
    scratch: Seq<Text>,
    kept: Seq<Text>,
    vals: spec_fn(Env, Record) -> Seq<Value>,
    turned: spec_fn(Env, Seq<Value>) -> Seq<Value>,
)
    requires
        scratch.len() == kept.len(),
        (fields + kept).no_duplicates(),
        (fields + scratch).no_duplicates(),
        forall|a: int, b: int|
            0 <= a < scratch.len() && 0 <= b < kept.len() ==> #[trigger] scratch[a]
                != #[trigger] kept[b],
        forall|e: Env, row: Record| #[trigger]
            vals(e, row) == Seq::new(
                kept.len(),
                |k: int|
                    put_together(
                        value_at(row, column_of(scratch[k])),
                        aggregates::separator_default(),
                    ),
            ),
        forall|e: Env, got: Seq<Value>| #[trigger]
            turned(e, got) == Seq::new(
                kept.len(),
                |k: int| put_together(got[k], aggregates::separator_default()),
            ),
    ensures
        remade(fields, scratch, kept, columns_named(kept), columns_named(scratch), vals, turned),
{
    reveal(remade);
    let of = columns_named(kept);
    let gone = columns_named(scratch);
    let n = fields.len() as int;
    assert forall|a: int, b: int|
        0 <= a < kept.len() && 0 <= b < kept.len() && a != b implies column_of(#[trigger] kept[a])
        != column_of(#[trigger] kept[b]) by {
        assert((fields + kept)[n + a] == kept[a] && (fields + kept)[n + b] == kept[b]);
        lemma_columns_apart(kept[a], kept[b]);
    }
    assert forall|a: int, b: int| 0 <= a < scratch.len() && 0 <= b < kept.len() implies column_of(
        #[trigger] scratch[a],
    ) != column_of(#[trigger] kept[b]) by {
        lemma_columns_apart(scratch[a], kept[b]);
    }
    assert forall|f: int| 0 <= f < fields.len() implies !gone.contains(
        column_of(#[trigger] fields[f]),
    ) && !of.contains(column_of(fields[f])) by {
        if gone.contains(column_of(fields[f])) {
            let a = choose|a: int| 0 <= a < gone.len() && gone[a] == column_of(fields[f]);
            assert((fields + scratch)[f] == fields[f] && (fields + scratch)[n + a] == scratch[a]);
            lemma_columns_apart(fields[f], scratch[a]);
        }
        if of.contains(column_of(fields[f])) {
            let a = choose|a: int| 0 <= a < of.len() && of[a] == column_of(fields[f]);
            assert((fields + kept)[f] == fields[f] && (fields + kept)[n + a] == kept[a]);
            lemma_columns_apart(fields[f], kept[a]);
        }
    }
    assert forall|k: int| 0 <= k < kept.len() implies !gone.contains(column_of(#[trigger] kept[k]))
        && (of.contains(column_of(kept[k])) || scratch.contains(kept[k])) by {
        if gone.contains(column_of(kept[k])) {
            let a = choose|a: int| 0 <= a < gone.len() && gone[a] == column_of(kept[k]);
            assert(column_of(scratch[a]) != column_of(kept[k]));
        }
        assert(of[k] == column_of(kept[k]));
    }
    assert forall|j: int| 0 <= j < scratch.len() implies gone.contains(
        column_of(#[trigger] scratch[j]),
    ) || kept.contains(scratch[j]) by {
        assert(gone[j] == column_of(scratch[j]));
    }
    assert forall|i: int| 0 <= i < of.len() implies exists|k: int|
        0 <= k < kept.len() && column_of(#[trigger] kept[k]) == #[trigger] of[i] by {
        assert(column_of(kept[i]) == of[i]);
    }
    assert forall|e: Env, values: Seq<Value>, got: Seq<Value>, k: int|
        values.len() == fields.len() && got.len() == scratch.len() && 0 <= k
            < kept.len() implies #[trigger] turned(e, got)[k] == {
        let row = #[trigger] general_row(fields, values, scratch, got);
        let at = column_of(kept[k]);
        if of.contains(at) {
            vals(e, row)[crate::cql::flow::maps::last_of(of, at)]
        } else {
            value_at(row, at)
        }
    } by {
        let row = general_row(fields, values, scratch, got);
        let at = column_of(kept[k]);
        assert(of[k] == at);
        crate::cql::flow::layouts::lemma_last(of, at);
        let last = crate::cql::flow::maps::last_of(of, at);
        assert(0 <= last < of.len() && of[last] == at);
        if last != k {
            assert(column_of(kept[last]) != column_of(kept[k]));
        }
        assert((fields + scratch).no_duplicates());
        lemma_general_at(fields, values, scratch, got);
        assert(value_at(row, column_of(scratch[k])) == got[k]);
    }
}

/// `behind` one stage and then the last of some is behind them all.
proof fn lemma_piped_push(may: May, stages: Seq<Stage>, last: Stage)
    requires
        closed(may),
    ensures
        forall|g: Ground, after: Events| #[trigger]
            behind(behind(may, piped(stages)), last)(g, after) ==> behind(
                may,
                piped(stages.push(last)),
            )(g, after),
{
    let more = stages.push(last);
    assert(more.drop_last() =~= stages);
    assert(more.last() == last);
    if stages.len() == 0 {
        assert(piped(more) == last);
        assert forall|g: Ground, after: Events| #[trigger]
            behind(behind(may, piped(stages)), last)(g, after) implies behind(may, piped(more))(
            g,
            after,
        ) by {
            let (before, made) = choose|before: Events, made: Events| #[trigger]
                behind(may, piped(stages))(g, before) && #[trigger] last(g, before, made)
                    && all_alike(made, after);
            let (start, mid) = choose|start: Events, mid: Events| #[trigger]
                may(g, start) && #[trigger] piped(stages)(g, start, mid) && all_alike(mid, before);
            assert(all_alike(start, mid));
            assert(may(g, mid));
            assert(may(g, before));
        }
    } else {
        lemma_behind_both(may, composed(stages), last);
        assert(piped(more) == then(piped(stages), last));
    }
}

/// A flow of what some stages give is a flow of more.
proof fn lemma_flows_more(j: formal::Json, names: Names, s: Shape, less: May, more: May)
    requires
        flows(j, names, s, less),
        forall|g: Ground, after: Events| #[trigger] less(g, after) ==> more(g, after),
    ensures
        flows(j, names, s, more),
{
    let was = |g: Ground, rows: opentide_semantics::env::Table| sits(g, s, less, rows);
    let is = |g: Ground, rows: opentide_semantics::env::Table| sits(g, s, more, rows);
    assert forall|g: Ground, rows: opentide_semantics::env::Table| #[trigger]
        was(g, rows) implies is(g, rows) by {}
    lemma_table_less(j, names, was, is);
}

/// The events that `selfJoinFilter()` keeps have each field of the key.
proof fn lemma_filtered_keyed(stages: Seq<Stage>, fields: Seq<Text>, prefilter: bool)
    ensures
        forall|g: Ground, before: Events, after: Events| #[trigger]
            keys_filtered(stages, fields, prefilter, false)(g, before, after) ==> all_keyed(
                after,
                fields,
            ),
{
    assert forall|g: Ground, before: Events, after: Events| #[trigger]
        keys_filtered(stages, fields, prefilter, false)(g, before, after) implies all_keyed(
        after,
        fields,
    ) by {
        let holds = choose|holds: Seq<spec_fn(Event) -> bool>| #[trigger]
            crate::cql::stages::read::joins::decided_all(g, stages, holds)
                && crate::cql::stages::in_any_order(
                before.filter(
                    |e: Event|
                        crate::cql::stages::joins::has_the_key(before, fields, holds, prefilter, e)
                            != false,
                ),
                after,
            ) && crate::cql::stages::joins::self_join_filter(
                rows_asked(g),
                before,
                fields,
                holds,
                prefilter,
                after,
            );
        let keeps = |e: Event|
            crate::cql::stages::joins::has_the_key(before, fields, holds, prefilter, e) != false;
        let made = before.filter(keeps);
        assert(crate::cql::stages::in_any_order(made, after));
        let order = choose|order: Seq<int>|
            #![trigger opentide_semantics::env::is_order(order, made.len())]
            opentide_semantics::env::is_order(order, made.len()) && after =~= order.map_values(
                |i: int| made[i],
            );
        assert forall|k: int| 0 <= k < after.len() implies crate::cql::stages::joins::keyed(
            #[trigger] after[k],
            fields,
        ) by {
            let i = order[k];
            assert(0 <= order[k] < made.len());
            before.lemma_filter_pred(keeps, i);
            assert(keeps(made[i]));
        }
    }
}

/// A flow of what may be is one of it with no stage behind it.
proof fn lemma_flows_start(j: formal::Json, names: Names, s: Shape, may: May)
    requires
        flows(j, names, s, may),
    ensures
        flows(j, names, s, behind(may, piped(Seq::empty()))),
{
    let more = behind(may, piped(Seq::empty()));
    assert forall|g: Ground, after: Events| #[trigger] may(g, after) implies more(g, after) by {
        assert(all_alike(after, after));
        assert(piped(Seq::empty())(g, after, after));
    }
    lemma_flows_more(j, names, s, may, more);
}

/// A flow behind some stages and then one more is one behind them all.
proof fn lemma_flows_push(
    j: formal::Json,
    names: Names,
    s: Shape,
    may: May,
    stages: Seq<Stage>,
    last: Stage,
)
    requires
        closed(may),
        flows(j, names, s, behind(behind(may, piped(stages)), last)),
    ensures
        flows(j, names, s, behind(may, piped(stages.push(last)))),
{
    lemma_piped_push(may, stages, last);
    lemma_flows_more(
        j,
        names,
        s,
        behind(behind(may, piped(stages)), last),
        behind(may, piped(stages.push(last))),
    );
}

/// What `selfJoin()` says of these parts.
proof fn lemma_says_joined(
    query: Text,
    cols: Layout,
    call: Call,
    depth: nat,
    fields: Seq<Text>,
    kept: Seq<Text>,
    limit: nat,
    prefilter: bool,
    post: bool,
    pipelines: Seq<Pipeline>,
    stages: Seq<Stage>,
    again: Seq<Stage>,
    stage: Stage,
    after: Layout,
)
    requires
        call.name@ == "selfJoin"@,
        !call.stray,
        once_each(args_of(call)),
        of_parameters(
            args_of(call),
            seq!["collect"@, "field"@, "limit"@, "postfilter"@, "prefilter"@, "select"@, "where"@],
        ),
        (argument(args_of(call), "collect"@) is Some) != (argument(
            args_of(call),
            "select"@,
        ) is Some),
        names_given(args_of(call), "field"@) == Some(fields),
        names_given(args_of(call), kept_by(argument(args_of(call), "collect"@) is Some)) == Some(
            kept,
        ),
        switch(args_of(call), "prefilter"@, false) == Some(prefilter),
        switch(args_of(call), "postfilter"@, false) == Some(post),
        number_given(args_of(call), "limit"@, self_join_keys(), 1, Some(1000000)) == Some(limit),
        fields.len() > 0,
        kept.len() > 0,
        pipelines.len() > 0,
        items_given(args_of(call), "where"@).len() == pipelines.len(),
        forall|i: int|
            0 <= i < pipelines.len() ==> braced(items_given(args_of(call), "where"@)[i]) == Some(
                #[trigger] pipelines[i],
            ),
        inners(query, cols, pipelines, depth, stages),
        post ==> inners(query, after, pipelines, depth, again),
        stage == self_joined(
            stages,
            again,
            fields,
            prefilter,
            post,
            limit,
            kept,
            argument(args_of(call), "collect"@) is Some,
        ),
    ensures
        join_means(query, cols, call, depth, stage, after),
{
    reveal_strlit("join");
    reveal_strlit("selfJoin");
    let args = args_of(call);
    let items = items_given(args, "where"@);
    assert forall|i: int| 0 <= i < items.len() implies braced(#[trigger] items[i]) is Some by {
        assert(braced(items[i]) == Some(pipelines[i]));
    }
    assert(Seq::new(items.len(), |i: int| braced(items[i])->0) =~= pipelines);
    assert(braced_given(args, "where"@) == Some(pipelines));
    assert(inners(query, cols, pipelines, depth, stages) && (post ==> inners(
        query,
        after,
        pipelines,
        depth,
        again,
    )));
    lemma_self_join_of(
        query,
        cols,
        call,
        depth,
        fields,
        pipelines,
        prefilter,
        post,
        limit,
        kept,
        stages,
        again,
        stage,
        after,
    );
    assert(self_join_says(query, cols, call, depth, stage, after));
    reveal_with_fuel(join_means, 2);
    assert("selfJoin"@ != "join"@);
}

/// The places of two lists of names that have none in common are one list of names.
proof fn lemma_joined_apart(a: Seq<Text>, b: Seq<Text>)
    requires
        a.no_duplicates(),
        b.no_duplicates(),
        forall|i: int, k: int|
            0 <= i < a.len() && 0 <= k < b.len() ==> #[trigger] a[i] != #[trigger] b[k],
    ensures
        (a + b).no_duplicates(),
{
    let both = a + b;
    let n = a.len() as int;
    assert forall|x: int, y: int|
        0 <= x < both.len() && 0 <= y < both.len() && x != y implies both[x] != both[y] by {
        if x < n && y >= n {
            assert(a[x] != b[y - n]);
        } else if y < n && x >= n {
            assert(a[y] != b[x - n]);
        } else if x < n {
            assert(a[x] != a[y]);
        } else {
            assert(b[x - n] != b[y - n]);
        }
    }
}

} // verus!
/// The columns behind the grouping.
#[verus_spec(r =>
    ensures
        r.layout() == columns_behind(texts_of(fields@), texts_of(kept@)),
        r.kept().0 == Set::<Text>::empty(),
        r.kept().1.len() == 0,
)]
fn keyed_columns(fields: &[String], kept: &[String]) -> Columns {
    proof_decl! {
        let ghost to = grouped_to(texts_of(fields@), texts_of(kept@), worths_of(texts_of(kept@), false));
    }
    let mut cols = grouped_columns();
    let mut next = 0;
    proof! {
        assert(to.take(0) =~= Seq::empty());
        assert(cols.kept().0 =~= Set::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            next <= fields@.len(),
            to == grouped_to(texts_of(fields@), texts_of(kept@), worths_of(texts_of(kept@), false)),
            cols.layout() == sets_in(gathered(), to.take(next as int)),
            cols.kept().0 == Set::<Text>::empty(),
            cols.kept().1.len() == 0,
        decreases fields@.len() - next,
    ))]
    while next < fields.len() {
        cols.set(fields[next].as_str(), false);
        proof! {
            assert(to.take(next + 1).drop_last() =~= to.take(next as int));
            assert(to.take(next + 1).last() == (fields@[next as int]@, false));
            reveal_with_fuel(sets_in, 2);
            assert(cols.kept().0 =~= Set::empty());
        }
        next += 1;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= kept@.len(),
            to == grouped_to(texts_of(fields@), texts_of(kept@), worths_of(texts_of(kept@), false)),
            cols.layout() == sets_in(gathered(), to.take(fields@.len() + i)),
            cols.kept().0 == Set::<Text>::empty(),
            cols.kept().1.len() == 0,
        decreases kept@.len() - i,
    ))]
    while i < kept.len() {
        cols.set(kept[i].as_str(), false);
        proof! {
            let at = fields@.len() + i;
            assert(to.take(at + 1).drop_last() =~= to.take(at));
            assert(to.take(at + 1).last() == (kept@[i as int]@, false));
            reveal_with_fuel(sets_in, 2);
            assert(cols.kept().0 =~= Set::empty());
        }
        i += 1;
    }
    proof! { assert(to.take((fields@.len() + kept@.len()) as int) =~= to); }
    cols
}

/// Whether no name of one list is in another.
#[verus_spec(r =>
    ensures
        r ==> forall|a: int, b: int|
            0 <= a < of@.len() && 0 <= b < others@.len() ==> (#[trigger] of@[a])@
                != (#[trigger] others@[b])@,
)]
fn names_apart(of: &[String], others: &[String]) -> bool {
    let mut a = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a <= of@.len(),
            forall|i: int, b: int|
                0 <= i < a && 0 <= b < others@.len() ==> (#[trigger] of@[i])@
                    != (#[trigger] others@[b])@,
        decreases of@.len() - a,
    ))]
    while a < of.len() {
        let mut b = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                a < of@.len(),
                b <= others@.len(),
                forall|k: int| 0 <= k < b ==> of@[a as int]@ != (#[trigger] others@[k])@,
            decreases others@.len() - b,
        ))]
        while b < others.len() {
            if of[a] == others[b] {
                return false;
            }
            b += 1;
        }
        a += 1;
    }
    true
}

#[verus_verify]
impl Lowerer<'_> {
    /// `selfJoin()` as its nodes. Where the call is not of a form that is lowered, the flow
    /// and the plans are as they were.
    #[verus_spec(r =>
        requires
            crate::cql::steps::pending_holds(),
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            call.name@ == "selfJoin"@,
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            has_all(final(self).plans(), old(self).plans()),
            !r ==> *final(flow) == *old(flow) && final(self).plans() == old(self).plans(),
            r ==> final(flow).told(final(self).query@, final(self).plans())
                && staged(*final(flow))
                && exists|s: Stage|
                    join_means(old(self).query@, old(flow).cols.layout(), *call, old(self).depth as nat, s, final(flow).cols.layout())
                        && final(flow).may() == #[trigger] behind(old(flow).may(), s),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::exec_allows_no_decreases_clause)]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    pub(super) fn self_join_step(&mut self, call: &Call, flow: &mut Flow, at: ByteSpan) -> bool {
        proof_decl! {
            let ghost (query, depth, cols) = (self.query@, self.depth as nat, flow.cols.layout());
            let ghost (was, had) = (flow.may(), self.plans());
            let ghost args = args_of(*call);
        }
        proof! {
            reveal_strlit("collect");
            reveal_strlit("select");
            reveal_strlit("max");
            reveal_strlit("_count");
        }
        let parameters = [
            "collect",
            "field",
            "limit",
            "postfilter",
            "prefilter",
            "select",
            "where",
        ];
        if call.stray || self.depth >= DEPTH - 1 || !each_once(call, &parameters) {
            return false;
        }
        proof! {
            assert(parameters@.map_values(|one: &str| one@) =~= seq!["collect"@, "field"@, "limit"@,
                "postfilter"@, "prefilter"@, "select"@, "where"@]);
        }
        let collect = given(call, "collect").is_some();
        if collect == given(call, "select").is_some() {
            return false;
        }
        let Some(fields) = names_written(call, "field") else {
            return false;
        };
        if fields.len() >= u32::MAX as usize || !self.grouped_texts(&fields, &flow.cols, at) {
            return false;
        }
        let Some(kept) = names_written(call, if collect { "collect" } else { "select" }) else {
            return false;
        };
        if !self.grouped_texts(&kept, &flow.cols, at) || !names_apart(&fields, &kept) {
            return false;
        }
        let timed = collect || events_by_time(&flow.cols);
        if !timed {
            return false;
        }
        let Some(prefilter) = switched(call, "prefilter", false) else {
            return false;
        };
        let Some(post) = switched(call, "postfilter", false) else {
            return false;
        };
        let (limit, _most) = match given(call, "limit") {
            None => (Limit::by(From::Default, KEYS), KEYS),
            Some(arg) => {
                let Some(text) = text_written(arg) else {
                    return false;
                };
                // No page says that `selfJoin()` takes "max".
                if text.as_str() == "max" {
                    return false;
                }
                let Some(most) = groups_written(arg) else {
                    return false;
                };
                (Limit::stated(most), most)
            }
        };
        proof! {
            assert(limit.formal() == _most.formal() || limit.formal() == crate::made::nodes::by_whom(
                _most.formal(),
                From::Default,
            ));
            assert(number_given(args, "limit"@, self_join_keys(), 1, Some(1000000)) == Some(_most as nat)) by {
                if let Some(arg) = argument(args, "limit"@) {
                    assert(number_in(args, "limit"@, aggregates::group_limit_default(), 1, Some(1000000), Some(1000000)) == Some(_most as nat));
                }
            }
        }
        let Some(written) = given(call, "where") else {
            return false;
        };
        let Some(clauses) = self.read_clauses(written, &flow.cols) else {
            return false;
        };
        let behind_cols = keyed_columns(&fields, &kept);
        let again = if post {
            let Some(again) = self.read_clauses(written, &behind_cols) else {
                return false;
            };
            Some(again)
        } else {
            None
        };
        // The scratch columns of `collect()`, which no key and no named field has.
        let mut scratch: Vec<String> = Vec::new();
        if collect {
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= kept@.len(),
                    scratch@.len() == k,
                    self.query == old(self).query,
                    self.depth == old(self).depth,
                    self.plans() == had,
                decreases kept@.len() - k,
            ))]
            while k < kept.len() {
                scratch.push(self.name("values"));
                k += 1;
            }
            if !each_once_named(&scratch)
                || !names_apart(&fields, &scratch)
                || !names_apart(&scratch, &kept)
            {
                return false;
            }
        }

        proof_decl! {
            let ghost names = texts_of(fields@);
            let ghost named = texts_of(kept@);
            let ghost (says, pipelines) = choose|says: Seq<Seq<Test>>, pipelines: Seq<Pipeline>|
                #[trigger] clauses_read(had, query, cols, depth, *written, clauses@, says, pipelines);
        }
        proof! {
            lemma_items_once(args, "where"@, *written);
            assert forall|f: int| 0 <= f < names.len() implies (#[trigger] names[f]).len() > 0
                && names[f] != aggregates::count_as() by {
                assert(names[f] == fields@[f]@);
            }
            assert forall|k: int| 0 <= k < named.len() implies (#[trigger] named[k]).len() > 0 by {
                assert(named[k] == kept@[k]@);
            }
            assert forall|i: int, k: int| 0 <= i < names.len() && 0 <= k < named.len()
                implies #[trigger] names[i] != #[trigger] named[k] by {
                assert(names[i] == fields@[i]@ && named[k] == kept@[k]@);
            }
            lemma_joined_apart(names, named);
        }
        proof_with! { Ghost(*written), Ghost(says), Ghost(pipelines) }
        self.by_clauses(&fields, &clauses, prefilter, None, flow, at);
        proof_decl! {
            let ghost by_key = keys_filtered(stages_of(query, cols, says), names, prefilter, false);
            let ghost collated = then(by_key, key_rows(names, _most as nat, named, collect));
            let ghost may = flow.may();
        }

        proof_with! { Ghost(_most), Ghost(was), Ghost(by_key) }
        self.keyed_rows(&fields, &kept, &scratch, collect, limit, flow, at);

        proof! {
            if again is None {
                    let cols1 = columns_behind(names, named);
                    let stages = stages_of(query, cols, says);
                    let stage = self_joined(stages, Seq::empty(), names, prefilter, false, _most as nat, named, collect);
                    assert(stage == collated);
                    lemma_says_joined(query, cols, *call, depth, names, named, _most as nat, prefilter, false,
                        pipelines, stages, Seq::empty(), stage, cols1);
                    assert(flow.may() == behind(was, stage));
            }
        }
        if let Some(again) = again {
            proof_decl! {
                let ghost (says_again, read_again) = choose|says: Seq<Seq<Test>>, pipelines: Seq<Pipeline>|
                    #[trigger] clauses_read(had, query, columns_behind(names, named), depth, *written, again@, says, pipelines);
            }
            proof_with! { Ghost(had), Ghost(says_again), Ghost(behind(was, collated)) }
            self.filtered_again(&again, flow);
            proof! {
                let cols1 = columns_behind(names, named);
                let stages = stages_of(query, cols1, says_again);
                assert(read_again =~= pipelines) by {
                    assert forall|i: int| 0 <= i < pipelines.len() implies read_again[i] == pipelines[i] by {
                        assert(braced(items_of(*written)[i]) == Some(pipelines[i]));
                        assert(braced(items_of(*written)[i]) == Some(read_again[i]));
                    }
                }
                assert forall|i: int| 0 <= i < pipelines.len() implies inner(query, cols1, pipelines[i], depth,
                    #[trigger] stages[i]) by {
                    assert(clause_read(had, query, cols1, (depth + 1) as nat, read_again[i].steps@, again@[i]@,
                        says_again[i]));
                    lemma_inner(query, cols1, pipelines[i], depth, says_again[i]);
                }
                let stage = self_joined(stages_of(query, cols, says), stages, names, prefilter, true,
                    _most as nat, named, collect);
                lemma_behind_both(was, collated, piped(stages));
                assert(stage == then(collated, piped(stages)));
                lemma_flows_more(flow.plan.formal(), self.plans(), flow.shape(query),
                    behind(behind(was, collated), piped(stages)), behind(was, stage));
                flow.said@ = behind(was, stage);
                lemma_behind_closed(was, stage);
                lemma_says_joined(query, cols, *call, depth, names, named, _most as nat, prefilter, true,
                    pipelines, stages_of(query, cols, says), stages, stage, cols1);
                assert(flow.may() == behind(was, stage));
            }
        }
        true
    }

    /// The grouping by the key: one row for each key with what `collect()` or
    /// `selectLast()` gives of its events.
    #[verus_spec(
        with Ghost(most): Ghost<u32>, Ghost(was): Ghost<May>, Ghost(by_key): Ghost<Stage>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            0 < fields@.len() < u32::MAX,
            kept@.len() > 0,
            most >= 1,
            limit.formal() == most.formal() || exists|who: From| #[trigger]
                crate::made::nodes::by_whom(most.formal(), who) == limit.formal(),
            texts_of(fields@).no_duplicates(),
            texts_of(kept@).no_duplicates(),
            (texts_of(fields@) + texts_of(kept@)).no_duplicates(),
            forall|k: int| 0 <= k < fields@.len() ==> (#[trigger] fields@[k])@.len() > 0
                && fields@[k]@ != aggregates::count_as()
                && !known_number(old(flow).cols.layout(), fields@[k]@),
            forall|k: int| 0 <= k < kept@.len() ==> (#[trigger] kept@[k])@.len() > 0
                && !known_number(old(flow).cols.layout(), kept@[k]@),
            !collect ==> !old(flow).cols.layout().made.contains(column_of("@timestamp"@))
                && !old(flow).cols.layout().lists.contains(column_of("@timestamp"@)),
            collect ==> scratch@.len() == kept@.len()
                && texts_of(scratch@).no_duplicates()
                && (forall|a: int, b: int| 0 <= a < fields@.len() && 0 <= b < scratch@.len()
                    ==> (#[trigger] fields@[a])@ != (#[trigger] scratch@[b])@)
                && (forall|a: int, b: int| 0 <= a < scratch@.len() && 0 <= b < kept@.len()
                    ==> (#[trigger] scratch@[a])@ != (#[trigger] kept@[b])@),
            old(flow).may() == behind(was, by_key),
            forall|g: Ground, before: Events, after: Events| #[trigger]
                by_key(g, before, after) ==> all_keyed(after, texts_of(fields@)),
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).told(final(self).query@, final(self).plans()),
            staged(*final(flow)),
            final(flow).cols.layout() == columns_behind(texts_of(fields@), texts_of(kept@)),
            final(flow).cols.kept().1.len() == 0,
            final(flow).may() == behind(was, then(by_key, key_rows(texts_of(fields@), most as nat,
                texts_of(kept@), collect))),
    )]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    #[expect(
        clippy::too_many_arguments,
        reason = "the parts of one grouping, and its ghosts"
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    fn keyed_rows(
        &mut self,
        fields: &[String],
        kept: &[String],
        scratch: &[String],
        collect: bool,
        limit: Limit<u32>,
        flow: &mut Flow,
        at: ByteSpan,
    ) {
        proof_decl! {
            let ghost (query, plans) = (self.query@, self.plans());
            let ghost s = flow.shape(query);
            let ghost may = flow.may();
            let ghost names = texts_of(fields@);
            let ghost named = texts_of(kept@);
            let ghost worths = worths_of(named, collect);
            let ghost said = said_for(named, collect);
            let ghost under_said = if collect {
                named.map_values(|f: Text| says_texts(f, COLLECTED_MOST as nat))
            } else {
                said
            };
            let ghost under_names = if collect { texts_of(scratch@) } else { named };
        }
        let pairs = self.named_keys(fields, &flow.cols, at);
        let mut aggs: Vec<Aggregate> = Vec::new();
        let mut k = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                k <= kept@.len(),
                aggs@.len() == k,
                self.query@ == query,
                self.plans() == plans,
                s.query == query,
                s.cols == flow.cols.layout(),
                *flow == *old(flow),
                named == texts_of(kept@),
                worths == worths_of(named, collect),
                said == said_for(named, collect),
                under_said == (if collect { named.map_values(|f: Text| says_texts(f, COLLECTED_MOST as nat)) } else { said }),
                under_names == (if collect { texts_of(scratch@) } else { named }),
                collect ==> scratch@.len() == kept@.len(),
                forall|i: int| 0 <= i < kept@.len() ==> (#[trigger] kept@[i])@.len() > 0
                    && !known_number(flow.cols.layout(), kept@[i]@),
                !collect ==> !flow.cols.layout().made.contains(column_of("@timestamp"@))
                    && !flow.cols.layout().lists.contains(column_of("@timestamp"@)),
                forall|i: int| 0 <= i < k ==> says_in(plans, s, crate::form::Value::formal(#[trigger] aggs@[i]),
                    column_of(under_names[i]), under_said[i]),
            decreases kept@.len() - k,
        ))]
        while k < kept.len() {
            proof! { assert(kept@[k as int]@.len() > 0); }
            let one = if collect {
                proof_with! { Ghost(s) }
                self.collected_aggregate(scratch[k].as_str(), kept[k].as_str(), &flow.cols, at)
            } else {
                proof_with! { Ghost(s) }
                self.latest_aggregate(kept[k].as_str(), &flow.cols, at)
            };
            aggs.push(one);
            proof! {
                assert(named[k as int] == kept@[k as int]@);
                if !collect {
                    assert(worths[k as int] == Worth::Latest(named[k as int]));
                    assert(said[k as int] == crate::cql::flow::folds_list::says_latest(named[k as int]));
                }
            }
            k += 1;
        }
        proof_decl! { let ghost functions = aggs@; }
        proof_decl! { let ghost keyed = pairs@; }
        let keys = Keys::by(pairs, MissingKey::Same);
        proof_decl! { let ghost (listed_keys, options) = (keys.of(), keys.options()); }
        proof_decl! {
            let ghost listed = aggs@.map_values(|one: Aggregate| crate::form::Value::formal(one));
        }
        let input = std::mem::replace(&mut flow.plan, Plan::named(""));
        proof_decl! { let ghost under = input.formal(); }
        let grouped = input.group(keys, aggs, OnEmpty::None);
        proof_decl! { let ghost bare_node = grouped.formal(); }
        let group = grouped.at_most(limit, PastGroups::Partial);
        proof_decl! { let ghost node = group.formal(); }
        proof_decl! { let ghost limited = limit.formal(); }
        proof! {
            assert(listed_keys == keyed);
            assert(options =~= seq![("missing_key"@, MissingKey::Same.formal())]);
            let base = seq![
                ("input"@, under),
                ("keys"@, each_pair(keyed)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("aggs"@, formal::Json::List(listed)),
            ];
            assert(is_node(bare_node, "group"@, base)) by {
                assert(crate::made::each(functions) =~= formal::Json::List(listed));
                assert(seq![("input"@, under), ("keys"@, each_pair(listed_keys))]
                    + options + seq![("aggs"@, crate::made::each(functions))] + Seq::empty()
                    =~= base);
            }
            let more = seq![
                ("max_groups"@, limited),
                ("past"@, PastGroups::Partial.formal()),
            ];
            assert(is_node(node, "group"@, base + more));
            assert(base + more =~= seq![
                ("input"@, under),
                ("keys"@, each_pair(keyed)),
                ("missing_key"@, MissingKey::Same.formal()),
                ("aggs"@, formal::Json::List(listed)),
                ("max_groups"@, limited),
                ("past"@, PastGroups::Partial.formal()),
            ]);
        }
        flow.plan = placed::plan(&self.s, group, at);
        proof_decl! {
            let ghost placed_g = flow.plan.formal();
            let ghost mut set_g: Seq<(String, Term)> = Seq::empty();
            let ghost mut mapped_g = placed_g;
            let ghost mut again_g = placed_g;
            let ghost mut dropped_g = placed_g;
            let ghost mut gone_g: Seq<String> = Seq::empty();
        }
        if collect {
            let mut set: Vec<(String, Term)> = Vec::new();
            let mut gone: Vec<String> = Vec::new();
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= kept@.len(),
                    scratch@.len() == kept@.len(),
                    set@.len() == k,
                    gone@.len() == k,
                    self.query@ == query,
                    self.plans() == plans,
                    forall|i: int| 0 <= i < k ==> (#[trigger] set@[i]).0@ == column_of(kept@[i]@),
                    forall|i: int| 0 <= i < k ==> (#[trigger] gone@[i])@ == column_of(scratch@[i]@),
                    forall|w: World, here: Scope, i: int|
                        0 <= i < k && holds(here.row, column_of(scratch@[i]@))
                            ==> #[trigger] crate::told::worth(w, set@[i].1, here,
                                put_together(value_at(here.row, column_of(scratch@[i]@)), seq!['\n'])),
                decreases kept@.len() - k,
            ))]
            while k < kept.len() {
                proof! {
                    reveal_strlit("\n");
                    assert("\n"@ =~= seq!['\n']);
                }
                let column = stored(kept[k].as_str());
                let value = self.together_term(scratch[k].as_str(), "\n", at);
                set.push((column, value));
                gone.push(stored(scratch[k].as_str()));
                k += 1;
            }
            proof! { set_g = set@; }
            let input = std::mem::replace(&mut flow.plan, Plan::named(""));
            let mapped = input.map(set);
            proof! { mapped_g = mapped.formal(); }
            let again = placed::plan(&self.s, mapped, at);
            proof! {
                again_g = again.formal();
                gone_g = gone@;
            }
            let dropped = again.without(gone);
            proof! { dropped_g = dropped.formal(); }
            flow.plan = placed::plan(&self.s, dropped, at);
        }
        self.closes(&flow.cols);
        flow.cols = keyed_columns(fields, kept);
        flow.aggregated = true;
        proof! {
            let t = flow.shape(query);
            let inner = keeping(named, collect);
            let reading = key_reading(names, most as nat, named, collect);
            let collated = then(by_key, key_rows(names, most as nat, named, collect));
            assert(flow.cols.kept().1 =~= Seq::empty());
            assert(t.by == by_keys(Seq::empty(), false));
            assert forall|g: Ground, row: Record| #[trigger] (t.also)(g, row) by {
                assert(flow.cols.kept().0 =~= Set::empty());
            }
            assert forall|f: int| 0 <= f < names.len() implies (#[trigger] names[f]).len() > 0
                && names[f] != aggregates::count_as() by {
                assert(names[f] == fields@[f]@);
            }
            assert forall|j: int| 0 <= j < named.len() implies (#[trigger] named[j]).len() > 0 by {
                assert(named[j] == kept@[j]@);
            }
            lemma_kept_answers(t, names, named, collect);
            assert(can_group(names));
            assert forall|f: int| 0 <= f < names.len() implies (#[trigger] keyed[f]).0@ == column_of(
                names[f],
            ) && worth_there(plans, s.query, s.cols, keyed[f].1, text_said(names[f])) by {
                assert(names[f] == fields@[f]@);
            }
            assert forall|i: int| 0 <= i < listed.len() implies says_in(
                plans,
                s,
                #[trigger] listed[i],
                column_of(under_names[i]),
                under_said[i],
            ) by {
                assert(listed[i] == crate::form::Value::formal(functions[i]));
            }
            // The rows of the events that the clauses kept, each of which has its key.
            let before_keyed = |events: Events| all_keyed(events, names);
            assert forall|q: crate::cql::stages::Asked, before: Events, after: Events|
                aggregates::group_by(q, before, names, as_function(q, inner), most as nat, after)
                    && as_many(before, names, most as nat, after.len())
                    implies #[trigger] (reading.gives)(q, before, after) by {
                if all_keyed(before, names) {
                    lemma_group_by_grouped(q, before, names, most as nat, named, collect, after);
                }
            }
            if collect {
                let drawn = texts_of(scratch@);
                assert forall|i: int, k: int| 0 <= i < names.len() && 0 <= k < drawn.len()
                    implies #[trigger] names[i] != #[trigger] drawn[k] by {
                    assert(names[i] == fields@[i]@ && drawn[k] == scratch@[k]@);
                }
                lemma_joined_apart(names, drawn);
                assert forall|a: int, b: int| 0 <= a < drawn.len() && 0 <= b < named.len()
                    implies #[trigger] drawn[a] != #[trigger] named[b] by {
                    assert(drawn[a] == scratch@[a]@ && named[b] == kept@[b]@);
                }
                assert forall|i: int| 0 <= i < set_g.len() implies (#[trigger] set_g[i]).0@ == column_of(
                    named[i],
                ) by {
                    assert(named[i] == kept@[i]@);
                }
                assert forall|i: int| 0 <= i < gone_g.len() implies (#[trigger] gone_g[i])@ == column_of(
                    drawn[i],
                ) by {
                    assert(drawn[i] == scratch@[i]@);
                }
                assert forall|w: World, here: Scope, i: int|
                    0 <= i < set_g.len() && holds(here.row, column_of(drawn[i]))
                        implies #[trigger] crate::told::worth(w, set_g[i].1, here,
                            put_together(value_at(here.row, column_of(drawn[i])), aggregates::separator_default())) by {
                    assert(drawn[i] == scratch@[i]@);
                }
                lemma_collects_flows(node, placed_g, mapped_g, again_g, dropped_g, under, set_g, gone_g,
                    plans, s, may, t, names, keyed, listed, drawn, named, limited, most, reading);
                lemma_as_flows(flow.plan.formal(), dropped_g, plans, t, behind(may, alone(reading)));
            } else {
                lemma_general_flows(node, under, plans, s, may, t, names, keyed, listed, named, said,
                    limited, most, inner, reading);
                lemma_as_flows(flow.plan.formal(), node, plans, t, behind(may, alone(reading)));
            }
            lemma_collated(was, by_key, names, most as nat, named, collect);
            lemma_flows_more(flow.plan.formal(), plans, t, behind(may, alone(reading)), behind(was, collated));
            flow.said@ = behind(was, collated);
            lemma_behind_closed(was, collated);
            lemma_no_elements(grouped_to(names, named, worths_of(named, false)));
            assert(columns(flow.cols.kept().1).len() == 0);
        }
    }

    /// The filters of each clause once more, over the rows of the keys.
    #[verus_spec(
        with Ghost(had): Ghost<Names>, Ghost(says): Ghost<Seq<Seq<Test>>>, Ghost(base): Ghost<May>
        requires
            old(flow).told(old(self).query@, old(self).plans()),
            staged(*old(flow)),
            old(flow).cols.kept().1.len() == 0,
            has_all(old(self).plans(), had),
            old(flow).may() == base,
            closed(base),
            says.len() == clauses@.len(),
            forall|c: int| 0 <= c < clauses@.len() ==> {
                &&& (#[trigger] says[c]).len() == clauses@[c]@.len()
                &&& forall|k: int| 0 <= k < clauses@[c]@.len() ==> true_there(had, old(self).query@,
                    old(flow).cols.layout(), (#[trigger] clauses@[c]@[k]).0, says[c][k])
            },
        ensures
            final(self).query == old(self).query,
            final(self).depth == old(self).depth,
            final(self).plans() == old(self).plans(),
            final(flow).cols == old(flow).cols,
            staged(*final(flow)),
            final(flow).told(final(self).query@, final(self).plans()),
            final(flow).may() == behind(base, piped(stages_of(old(self).query@,
                old(flow).cols.layout(), says))),
    )]
    #[expect(clippy::too_many_lines, reason = "much of it is the proof")]
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn filtered_again(&mut self, clauses: &[Vec<(Predicate, ByteSpan)>], flow: &mut Flow) {
        proof_decl! {
            let ghost (query, plans, cols) = (self.query@, self.plans(), flow.cols.layout());
            let ghost t = flow.shape(query);
            let ghost all = stages_of(query, cols, says);
        }
        proof! {
            lemma_by_keys(flow.cols.kept().1, false);
            lemma_flows_start(flow.plan.formal(), plans, t, base);
            assert(all.take(0) =~= Seq::empty());
        }
        let mut c = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                c <= clauses@.len(),
                says.len() == clauses@.len(),
                self.query == old(self).query,
                self.query@ == query,
                self.depth == old(self).depth,
                self.plans() == plans,
                has_all(plans, had),
                closed(base),
                flow.cols == old(flow).cols,
                flow.aggregated == old(flow).aggregated,
                cols == flow.cols.layout(),
                t == flow.shape(query),
                an_order(t.by),
                all == stages_of(query, cols, says),
                staged(*flow),
                flows(flow.plan.formal(), plans, t, behind(base, piped(all.take(c as int)))),
                forall|c: int| 0 <= c < clauses@.len() ==> {
                    &&& (#[trigger] says[c]).len() == clauses@[c]@.len()
                    &&& forall|k: int| 0 <= k < clauses@[c]@.len() ==> true_there(had, query,
                        cols, (#[trigger] clauses@[c]@[k]).0, says[c][k])
                },
            decreases clauses@.len() - c,
        ))]
        while c < clauses.len() {
            let clause = &clauses[c];
            proof_decl! {
                let ghost before = behind(base, piped(all.take(c as int)));
                let ghost steps = passes(query, cols, says[c as int]);
            }
            proof! {
                lemma_behind_closed(base, piped(all.take(c as int)));
                lemma_flows_start(flow.plan.formal(), plans, t, before);
                assert(steps.take(0) =~= Seq::empty());
                assert(says[c as int].len() == clause@.len());
            }
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= clause@.len(),
                    c < clauses@.len(),
                    clause@ == clauses@[c as int]@,
                    steps == passes(query, cols, says[c as int]),
                    says[c as int].len() == clause@.len(),
                    self.query == old(self).query,
                    self.query@ == query,
                    self.depth == old(self).depth,
                    self.plans() == plans,
                    has_all(plans, had),
                    closed(before),
                    flow.cols == old(flow).cols,
                    flow.aggregated == old(flow).aggregated,
                    cols == flow.cols.layout(),
                    t == flow.shape(query),
                    an_order(t.by),
                    staged(*flow),
                    flows(flow.plan.formal(), plans, t, behind(before, piped(steps.take(k as int)))),
                    forall|k: int| 0 <= k < clause@.len() ==> true_there(had, query,
                        cols, (#[trigger] clause@[k]).0, says[c as int][k]),
                decreases clause@.len() - k,
            ))]
            while k < clause.len() {
                let (test, step) = &clause[k];
                proof_decl! {
                    let ghost one = says[c as int][k as int];
                    let ghost may = behind(before, piped(steps.take(k as int)));
                }
                let condition = test.again();
                proof! {
                    assert(true_there(had, query, cols, clause@[k as int].0, one));
                    lemma_true_more(had, plans, query, cols, *test, one);
                    lemma_same_test(plans, query, cols, condition, *test, one);
                }
                let input = std::mem::replace(&mut flow.plan, Plan::named(""));
                proof_decl! { let ghost under = input.formal(); }
                let node = input.filter(condition);
                proof_decl! { let ghost filtered = node.formal(); }
                proof! {
                    assert forall|p: means::Plan| #[trigger] says_plan(filtered, p) implies (p matches means::Plan::Filter { input: q, condition: found }
                        && says_plan(under, *q) && crate::made::says(condition.formal(), found)) by {}
                    lemma_filtered(filtered, under, plans, t, may, condition, one);
                }
                flow.plan = placed::plan(&self.s, node, *step);
                proof! {
                    assert(steps[k as int] == passing(query, cols, one));
                    lemma_as_flows(flow.plan.formal(), filtered, plans, t, behind(may, steps[k as int]));
                    lemma_flows_push(flow.plan.formal(), plans, t, before, steps.take(k as int), steps[k as int]);
                    assert(steps.take(k as int).push(steps[k as int]) =~= steps.take(k + 1));
                }
                k += 1;
            }
            proof! {
                assert(steps.take(k as int) =~= steps);
                assert(all[c as int] == piped(steps));
                lemma_flows_push(flow.plan.formal(), plans, t, base, all.take(c as int), all[c as int]);
                assert(all.take(c as int).push(all[c as int]) =~= all.take(c + 1));
            }
            c += 1;
        }
        proof! {
            assert(all.take(c as int) =~= all);
            flow.said@ = behind(base, piped(all));
            lemma_behind_closed(base, piped(all));
        }
    }
}

impl Lowerer<'_> {
    /// Whether the clauses of `postfilter` are filters of the rows of the keys too, for a
    /// call that `self_join_step` does not take. One that is not leaves the call to the
    /// vendor: its filter is never left out.
    pub(in crate::cql) fn asked_again(&mut self, call: &Call, keys: &[String]) -> bool {
        let Some(kept) = self
            .listed(call, "collect")
            .or_else(|| self.listed(call, "select"))
        else {
            return false;
        };
        let mut cols = grouped_columns();
        for name in keys.iter().chain(&kept) {
            cols.set(name, false);
        }
        call.all("where")
            .iter()
            .filter_map(crate::cql::join::subquery)
            .all(|clause| self.filters(clause, &cols).is_some())
    }
}
