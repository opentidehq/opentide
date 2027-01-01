//! `collect()` in a list of functions without keys: the `group` lists the texts under a
//! scratch column, one `map` puts them together under the field's column and another drops
//! the scratch column.
use opentide_semantics::env::{Env, Scope, Site, Table, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::keys::those;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, value_at};
use vstd::prelude::*;

use super::super::super::flow;
use super::super::super::flow::aggregates::members::{said_in, says_in};
use super::super::super::flow::columns::lemma_columns_apart;
use super::super::super::flow::folds::{
    Holds, Said, folded, grouped_row, row_of, says_at, says_of,
};
use super::super::super::flow::folds_collect::{
    lemma_put_together, put_together, says_collected, says_texts, texts_listed,
};
use super::super::super::flow::folds_list::{
    Worth, all_read_as, columns_named, lemma_in_list_row, lemma_list_flows, own_names, said_by,
    shown, shown_all, stands, typed,
};
use super::super::super::flow::folds_noughts::{
    lemma_folded_dressed, lemma_folded_mapped, lemma_grouped_columns, lemma_shown_of_none,
};
use super::super::super::flow::layouts::{lemma_last, sets_in};
use super::super::super::flow::maps::{
    last_of, lemma_drops, lemma_sets, lemma_then_holds, says_map,
};
use super::super::super::flow::ways::by_keys;
use super::super::super::meaning::column_of;
use super::super::super::stages::Events;
use super::super::super::stages::aggregates;
use super::super::super::stages::read::aggregates::{Reading, alone, gathered, stats_of};
use crate::form::{Term, Value as _};
use crate::made::each_pair;
use crate::made::nodes::is_node;
use crate::made::says_plan;
use crate::told::folded::{every, group_at, group_own, lemma_read_order, read_order};
use crate::told::plans::{Ground, Names};
use crate::told::rows::set_on;

verus! {

/// What an aggregate says of the rows of any group, it says of all rows.
pub(super) proof fn lemma_of_from_in(
    names: Names,
    s: flow::Shape,
    j: formal::Json,
    column: Text,
    said: Said,
)
    requires
        says_in(names, s, j, column, said),
    ensures
        says_of(names, s, j, column, said),
{
    assert forall|w: World, a: means::Aggregate, rows: Table, at: Scope| #[trigger]
        says_at(names, s, j, column, said, w, a, rows, at) by {
        let members = every(rows.len());
        let order = read_order(w.env, rows, at);
        lemma_read_order(w.env, rows, at);
        assert(said_in(
            names,
            s,
            j,
            column,
            said,
            w,
            a,
            rows,
            members,
            group_at(at).site,
            group_own(at),
            order,
        ));
        assert(those(rows, members) =~= rows);
    }
}

/// The row behind the two `map`s holds what the functions of the list say.
spec fn listed_said(names: Seq<Text>, worths: Seq<Worth>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|values: Seq<Value>|
            #![trigger shown_all(g.env, read, values)]
            values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                && forall|i: int|
                0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i])
}

/// A `group` of all rows that lists the texts of `collect()` under a scratch column, and the
/// two `map`s over it, are a flow of `stats()` of the functions.
pub(super) proof fn lemma_collected_list_flows(
    node: formal::Json,
    placed: formal::Json,
    mapped: formal::Json,
    again: formal::Json,
    dropped: formal::Json,
    set: Seq<(String, Term)>,
    drop: Seq<String>,
    plans: Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    of: Seq<Reading>,
    names: Seq<Text>,
    under: Seq<Text>,
    said: Seq<Said>,
    worths: Seq<Worth>,
    c: int,
    scratch: Text,
    field: Text,
    separator: Text,
    limit: nat,
)
    requires
        folded(node, plans, s, may, |e: Env| true, grouped_row(columns_named(under), said)),
        forall|p: means::Plan| #[trigger] says_plan(placed, p) ==> says_plan(node, p),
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
        0 <= c < names.len(),
        names[c] == field,
        under == names.update(c, scratch),
        own_names(names),
        own_names(under),
        !names.contains(scratch),
        worths.len() == names.len(),
        worths[c] == Worth::Collected(field, limit, separator),
        forall|i: int| 0 <= i < names.len() && i != c ==> !((#[trigger] worths[i]) is Count),
        said.len() == names.len(),
        said[c] == says_texts(field, limit),
        forall|i: int| 0 <= i < names.len() && i != c ==> #[trigger] said[i] == said_by(worths[i]),
        set.len() == 1,
        set[0].0@ == column_of(field),
        drop.map_values(|one: String| one@) == seq![column_of(scratch)],
        forall|w: World, here: Scope|
            holds(here.row, column_of(scratch)) ==> #[trigger] crate::told::worth(
                w,
                set[0].1,
                here,
                put_together(value_at(here.row, column_of(scratch)), separator),
            ),
        all_read_as(of, names, worths),
        t.cols == sets_in(gathered(), typed(names, worths)),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flow::flows(dropped, plans, t, flow::behind(may, alone(stats_of(of)))),
{
    let of_none = |e: Env| true;
    let cols = columns_named(under);
    let first = grouped_row(cols, said);
    let scratched = column_of(scratch);
    let target = column_of(field);
    let together = |vs: Seq<Value>| put_together(vs[c], separator);
    let mid = |g: Ground, read: Events, row: Record|
        exists|vs: Seq<Value>|
            #![trigger row_of(cols, vs)]
            vs.len() == names.len() && (forall|i: int|
                0 <= i < names.len() ==> (#[trigger] said[i])(g.env, read, vs[i])) && (forall|
                x: Text,
            | #[trigger]
                value_at(row, x) == if x == target {
                    put_together(vs[c], separator)
                } else {
                    value_at(row_of(cols, vs), x)
                });
    let last = listed_said(names, worths);
    assert(under[c] == scratch);
    lemma_columns_apart(field, scratch);
    lemma_folded_dressed(placed, node, plans, s, may, of_none, first);
    assert forall|p: means::Plan| #[trigger] says_plan(mapped, p) implies says_map(
        p,
        placed,
        set,
        None,
        Seq::empty(),
    ) by {
        lemma_sets(mapped, placed, set, p);
    }
    let values = |e: Env, row: Record| seq![put_together(value_at(row, scratched), separator)];
    let good = |e: Env, row: Record| holds(row, scratched);
    assert forall|w: World, here: Scope, k: int|
        #![trigger crate::told::worth(w, set[k].1, here, values(w.env, here.row)[k])]
        good(w.env, here.row) && 0 <= k < set.len() implies crate::told::worth(
        w,
        set[k].1,
        here,
        values(w.env, here.row)[k],
    ) by {}
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger first(g, read, row)]
        first(g, read, row) implies good(g.env, row) && forall|to: Seq<(Text, means::Term)>|
        #![trigger set_on(row, to, None, means::Naming { names: Seq::empty(), like: Seq::empty() }, values(g.env, row))]
        to.len() == set.len() && (forall|k: int|
            0 <= k < set.len() ==> (#[trigger] to[k]).0 == set[k].0@) ==> mid(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            ),
        ) by {
        let vs = choose|vs: Seq<Value>|
            #![trigger row_of(cols, vs)]
            vs.len() == cols.len() && row == row_of(cols, vs) && forall|k: int|
                0 <= k < cols.len() ==> (#[trigger] said[k])(g.env, read, vs[k]);
        lemma_grouped_columns(under, vs);
        assert(value_at(row, column_of(under[c])) == vs[c] && holds(row, column_of(under[c])));
        assert forall|to: Seq<(Text, means::Term)>|
            #![trigger set_on(row, to, None, means::Naming { names: Seq::empty(), like: Seq::empty() }, values(g.env, row))]
            to.len() == set.len() && (forall|k: int|
                0 <= k < set.len() ==> (#[trigger] to[k]).0 == set[k].0@) implies mid(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            ),
        ) by {
            let after = set_on(
                row,
                to,
                None,
                means::Naming { names: Seq::empty(), like: Seq::empty() },
                values(g.env, row),
            );
            let targets = seq![target];
            let put = values(g.env, row);
            assert(targets[0] == target);
            assert(to[0].0 == set[0].0@);
            assert forall|x: Text| #[trigger]
                value_at(after, x) == if x == target {
                    put_together(vs[c], separator)
                } else {
                    value_at(row_of(cols, vs), x)
                } by {
                lemma_then_holds(row, to, targets, put, None, Seq::empty(), x);
                lemma_last(targets, x);
                assert(targets.contains(x) <==> x == target) by {
                    if x == target {
                        assert(targets[0] == x);
                    }
                }
                if x == target {
                    assert(last_of(targets, x) == 0);
                }
            }
            assert(mid(g, read, after));
        }
    }
    lemma_folded_mapped(
        mapped,
        placed,
        set,
        Seq::empty(),
        plans,
        s,
        may,
        of_none,
        first,
        mid,
        values,
        good,
    );
    lemma_folded_dressed(again, mapped, plans, s, may, of_none, mid);
    let gone = drop.map_values(|one: String| one@);
    assert forall|p: means::Plan| #[trigger] says_plan(dropped, p) implies says_map(
        p,
        again,
        Seq::<(String, Term)>::empty(),
        None,
        gone,
    ) by {
        lemma_drops(dropped, again, drop, p);
    }
    let none = |e: Env, row: Record| Seq::<Value>::empty();
    let any = |e: Env, row: Record| true;
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger mid(g, read, row)]
        mid(g, read, row) implies any(g.env, row) && forall|to: Seq<(Text, means::Term)>|
        #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, none(g.env, row))]
        to.len() == Seq::<(String, Term)>::empty().len() ==> last(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                none(g.env, row),
            ),
        ) by {
        let vs = choose|vs: Seq<Value>|
            #![trigger row_of(cols, vs)]
            vs.len() == names.len() && (forall|i: int|
                0 <= i < names.len() ==> (#[trigger] said[i])(g.env, read, vs[i])) && (forall|
                x: Text,
            | #[trigger]
                value_at(row, x) == if x == target {
                    put_together(vs[c], separator)
                } else {
                    value_at(row_of(cols, vs), x)
                });
        let full = vs.update(c, put_together(vs[c], separator));
        lemma_in_list_row(under, vs);
        assert(said[c](g.env, read, vs[c]));
        let kept = choose|kept: Seq<Text>| #[trigger]
            aggregates::collected(read, field, limit, kept) && vs[c] == texts_listed(kept);
        lemma_put_together(kept, separator);
        assert forall|i: int| 0 <= i < names.len() implies said_by(#[trigger] worths[i])(
            g.env,
            read,
            full[i],
        ) by {
            if i == c {
                assert(aggregates::collected(read, field, limit, kept));
            } else {
                assert(said[i](g.env, read, vs[i]));
                assert(said[i] == said_by(worths[i]));
            }
        }
        assert(shown_all(g.env, read, full) =~= full) by {
            assert forall|i: int| 0 <= i < full.len() implies #[trigger] shown_all(
                g.env,
                read,
                full,
            )[i] == full[i] by {
                assert(said_by(worths[i])(g.env, read, full[i]));
                if read.len() == 0 {
                    lemma_shown_of_none(worths[i], g.env, read, full[i]);
                }
            }
        }
        assert forall|to: Seq<(Text, means::Term)>|
            #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, none(g.env, row))]
            to.len() == Seq::<(String, Term)>::empty().len() implies last(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                none(g.env, row),
            ),
        ) by {
            let after = set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                none(g.env, row),
            );
            assert(gone[0] == scratched);
            assert forall|x: Text| #[trigger]
                value_at(after, x) == if x == scratched {
                    Value::Missing
                } else {
                    value_at(row, x)
                } by {
                lemma_then_holds(row, to, Seq::empty(), Seq::empty(), None, gone, x);
                assert(gone.contains(x) <==> x == scratched) by {
                    if x == scratched {
                        assert(gone[0] == x);
                    }
                }
            }
            assert forall|i: int| 0 <= i < names.len() implies value_at(
                after,
                column_of(#[trigger] names[i]),
            ) == full[i] by {
                assert(names[i] != scratch);
                lemma_columns_apart(names[i], scratch);
                if i == c {
                    assert(value_at(row, target) == full[c]);
                } else {
                    assert(names[i] != field);
                    lemma_columns_apart(names[i], field);
                    assert(under[i] == names[i]);
                    assert(value_at(row_of(cols, vs), column_of(under[i])) == vs[i]);
                }
            }
            assert forall|x: Text| #[trigger]
                value_at(after, x) is Missing || exists|i: int|
                    0 <= i < names.len() && x == column_of(#[trigger] names[i]) by {
                if !(value_at(after, x) is Missing) {
                    assert(x != scratched);
                    if x == target {
                        assert(x == column_of(names[c]));
                    } else {
                        assert(!(value_at(row_of(cols, vs), x) is Missing));
                        let i = choose|i: int|
                            0 <= i < under.len() && x == column_of(#[trigger] under[i]);
                        assert(i != c);
                        assert(x == column_of(names[i]));
                    }
                }
            }
            assert(stands(names, shown_all(g.env, read, full), after));
        }
    }
    lemma_folded_mapped(
        dropped,
        again,
        Seq::empty(),
        gone,
        plans,
        s,
        may,
        of_none,
        mid,
        last,
        none,
        any,
    );
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger last(g, read, row)]
        last(g, read, row) implies exists|values: Seq<Value>|
        #![trigger shown_all(g.env, read, values)]
        values.len() == names.len() && stands(names, shown_all(g.env, read, values), row) && forall|
            i: int,
        |
            0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]) by {}
    lemma_list_flows(dropped, plans, s, may, of_none, last, t, of, names, worths);
}

} // verus!
