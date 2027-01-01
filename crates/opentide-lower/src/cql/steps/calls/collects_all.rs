//! `collect()` in a list of functions without keys: the `group` lists the texts under a
//! scratch column, one `map` puts them together under the field's column and another drops
//! the scratch column.
use opentide_semantics::env::{Env, Scope, Site, Table, is_order};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::keys::those;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::value::{Record, Text, Value, holds, over, value_at};
use vstd::prelude::*;

use super::super::super::flow;
use super::super::super::flow::aggregates::members::{said_in, says_in};
use super::super::super::flow::columns::lemma_columns_apart;
use super::super::super::flow::fit;
use super::super::super::flow::folds::{
    Holds, Said, folded, grouped_row, lemma_folds_flows, read_from, row_event, row_of, says_at,
    says_of,
};
use super::super::super::flow::folds_collect::{
    lemma_put_together, put_together, says_collected, says_texts, texts_listed,
};
use super::super::super::flow::folds_count::{a_row_of_none, says_all};
use super::super::super::flow::folds_list::{
    Worth, all_read_as, columns_named, headed, lemma_column_gives, lemma_in_list_row,
    lemma_list_flows, lemma_list_row, none_rows, only_field, own_names, part, reads_as_column,
    said_by, shown, shown_all, stands, typed,
};
use super::super::super::flow::folds_noughts::{
    lemma_folded_dressed, lemma_folded_mapped, lemma_grouped_columns, lemma_shown_of_none, no_sum,
    of_grouped,
};
use super::super::super::flow::layouts::{lemma_last, sets_in};
use super::super::super::flow::maps::{
    last_of, lemma_drops, lemma_sets, lemma_then_holds, says_map,
};
use super::super::super::flow::ways::by_keys;
use super::super::super::meaning::column_of;
use super::super::super::stages::aggregates;
use super::super::super::stages::read::aggregates::{Reading, alone, gathered, stats_of};
use super::super::super::stages::read::columns::rows_asked;
use super::super::super::stages::{Event, Events};
use super::lists::COLLECTED_MOST;
use crate::form::{Term, Value as _};
use crate::made::each_pair;
use crate::made::nodes::is_node;
use crate::made::says_plan;
use crate::told::applied::{
    lemma_keys, lemma_less_map, lemma_staying_dropped, lemma_staying_less, less,
};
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
pub(super) open spec fn listed_said(names: Seq<Text>, worths: Seq<Worth>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|values: Seq<Value>|
            #![trigger shown_all(g.env, read, values)]
            values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                && forall|i: int|
                0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i])
}

/// Whether each value is what its column's aggregate may say.
pub(super) open spec fn said_hold(
    said: Seq<Said>,
    e: Env,
    read: Events,
    values: Seq<Value>,
) -> bool {
    values.len() == said.len() && forall|i: int|
        0 <= i < said.len() ==> (#[trigger] said[i])(e, read, values[i])
}

/// The values with that of `collect()` put together.
pub(super) open spec fn joined(values: Seq<Value>, c: int, separator: Text) -> Seq<Value> {
    values.update(c, put_together(values[c], separator))
}

/// Whether a row has these values under the columns of these names, each of which it has,
/// and nothing else.
pub(super) open spec fn row_has(names: Seq<Text>, values: Seq<Value>, row: Record) -> bool {
    &&& forall|i: int|
        0 <= i < names.len() ==> holds(row, column_of(#[trigger] names[i])) && value_at(
            row,
            column_of(names[i]),
        ) == values[i]
    &&& forall|x: Text| #[trigger]
        value_at(row, x) is Missing || exists|i: int|
            0 <= i < names.len() && x == column_of(#[trigger] names[i])
}

/// A `group` that lists the texts of `collect()` under a scratch column, and the two `map`s
/// over it: its one row has the field's column in the scratch one's place.
pub(super) proof fn lemma_collected_folded(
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
    of_none: spec_fn(Env) -> bool,
    after: Holds,
    under: Seq<Text>,
    said: Seq<Said>,
    c: int,
    scratch: Text,
    field: Text,
    made: spec_fn(Env, Value) -> Value,
    fine: spec_fn(Value) -> bool,
)
    requires
        folded(node, plans, s, may, of_none, grouped_row(columns_named(under), said)),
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
        0 <= c < under.len(),
        under[c] == scratch,
        own_names(under),
        own_names(under.update(c, field)),
        !under.update(c, field).contains(scratch),
        scratch.len() > 0,
        said.len() == under.len(),
        forall|e: Env, read: Events, v: Value| #[trigger] said[c](e, read, v) ==> fine(v),
        set.len() == 1,
        set[0].0@ == column_of(field),
        drop.map_values(|one: String| one@) == seq![column_of(scratch)],
        forall|w: World, here: Scope|
            holds(here.row, column_of(scratch)) && fine(value_at(here.row, column_of(scratch)))
                ==> #[trigger] crate::told::worth(
                w,
                set[0].1,
                here,
                made(w.env, value_at(here.row, column_of(scratch))),
            ),
        forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
            #![trigger said_hold(said, g.env, read, values), after(g, read, row)]
            said_hold(said, g.env, read, values) && row_has(
                under.update(c, field),
                values.update(c, made(g.env, values[c])),
                row,
            ) ==> after(g, read, row),
    ensures
        folded(dropped, plans, s, may, of_none, after),
{
    let cols = columns_named(under);
    let first = grouped_row(cols, said);
    let finals = under.update(c, field);
    let scratched = column_of(scratch);
    let target = column_of(field);
    let mid = |g: Ground, read: Events, row: Record|
        exists|vs: Seq<Value>|
            #![trigger row_of(cols, vs)]
            said_hold(said, g.env, read, vs) && (forall|x: Text| #[trigger]
                value_at(row, x) == if x == target {
                    made(g.env, vs[c])
                } else {
                    value_at(row_of(cols, vs), x)
                }) && (forall|x: Text| #[trigger]
                holds(row, x) == (x == target || holds(row_of(cols, vs), x)));
    assert(finals[c] == field);
    assert(field != scratch) by {
        assert(finals.contains(field));
    }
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
    let values = |e: Env, row: Record| seq![made(e, value_at(row, scratched))];
    let good = |e: Env, row: Record| holds(row, scratched) && fine(value_at(row, scratched));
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
        assert(said_hold(said, g.env, read, vs));
        lemma_grouped_columns(under, vs);
        assert(value_at(row, column_of(under[c])) == vs[c] && holds(row, column_of(under[c])));
        assert(said[c](g.env, read, vs[c]));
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
            let none = means::Naming { names: Seq::empty(), like: Seq::empty() };
            let next = set_on(row, to, None, none, values(g.env, row));
            let targets = seq![target];
            let put = values(g.env, row);
            let given = Seq::new(to.len(), |k: int| (to[k].0, put[k]));
            assert(targets[0] == target);
            assert(to[0].0 == set[0].0@);
            lemma_staying_less(row, none, none);
            assert(next == over(row, given));
            assert forall|x: Text| #[trigger]
                value_at(next, x) == if x == target {
                    made(g.env, vs[c])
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
            assert forall|x: Text| #[trigger]
                holds(next, x) == (x == target || holds(row_of(cols, vs), x)) by {
                lemma_over(row, given, x);
                lemma_listed(given, x);
                if x == target {
                    assert(given[0].0 == x);
                }
            }
            assert(mid(g, read, next));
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
    let nothing = |e: Env, row: Record| Seq::<Value>::empty();
    let any = |e: Env, row: Record| true;
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger mid(g, read, row)]
        mid(g, read, row) implies any(g.env, row) && forall|to: Seq<(Text, means::Term)>|
        #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, nothing(g.env, row))]
        to.len() == Seq::<(String, Term)>::empty().len() ==> after(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                nothing(g.env, row),
            ),
        ) by {
        let vs = choose|vs: Seq<Value>|
            #![trigger row_of(cols, vs)]
            said_hold(said, g.env, read, vs) && (forall|x: Text| #[trigger]
                value_at(row, x) == if x == target {
                    made(g.env, vs[c])
                } else {
                    value_at(row_of(cols, vs), x)
                }) && (forall|x: Text| #[trigger]
                holds(row, x) == (x == target || holds(row_of(cols, vs), x)));
        let full = vs.update(c, made(g.env, vs[c]));
        lemma_in_list_row(under, vs);
        lemma_grouped_columns(under, vs);
        assert forall|to: Seq<(Text, means::Term)>|
            #![trigger set_on(row, to, None, means::Naming { names: gone, like: Seq::empty() }, nothing(g.env, row))]
            to.len() == Seq::<(String, Term)>::empty().len() implies after(
            g,
            read,
            set_on(
                row,
                to,
                None,
                means::Naming { names: gone, like: Seq::empty() },
                nothing(g.env, row),
            ),
        ) by {
            let naming = means::Naming { names: gone, like: Seq::empty() };
            let next = set_on(row, to, None, naming, nothing(g.env, row));
            let given = Seq::new(to.len(), |k: int| (to[k].0, nothing(g.env, row)[k]));
            let dropping = |name: Text| naming.names.contains(name);
            assert(given =~= Seq::empty());
            lemma_staying_dropped(row, naming);
            assert(gone[0] == scratched);
            assert forall|x: Text| #[trigger]
                holds(next, x) == (holds(row, x) && x != scratched) && value_at(next, x) == if x
                    == scratched {
                    Value::Missing
                } else {
                    value_at(row, x)
                } by {
                lemma_over(less(row, dropping), given, x);
                lemma_listed(given, x);
                lemma_less_map(row, dropping);
                lemma_keys(row, x);
                lemma_keys(less(row, dropping), x);
                assert(gone.contains(x) <==> x == scratched) by {
                    if x == scratched {
                        assert(gone[0] == x);
                    }
                }
                lemma_then_holds(row, to, Seq::empty(), Seq::empty(), None, gone, x);
            }
            assert forall|i: int| 0 <= i < finals.len() implies holds(
                next,
                column_of(#[trigger] finals[i]),
            ) && value_at(next, column_of(finals[i])) == full[i] by {
                assert(finals.contains(finals[i]));
                assert(finals[i].len() > 0);
                lemma_columns_apart(finals[i], scratch);
                if i == c {
                    assert(holds(row, target));
                    assert(value_at(row, target) == full[c]);
                } else {
                    assert(finals[i] == under[i]);
                    assert(finals[i] != field);
                    lemma_columns_apart(finals[i], field);
                    assert(value_at(row_of(cols, vs), column_of(under[i])) == vs[i]);
                    assert(holds(row_of(cols, vs), column_of(under[i])));
                    assert(holds(row, column_of(under[i])));
                }
            }
            assert forall|x: Text| #[trigger]
                value_at(next, x) is Missing || exists|i: int|
                    0 <= i < finals.len() && x == column_of(#[trigger] finals[i]) by {
                if !(value_at(next, x) is Missing) {
                    assert(x != scratched);
                    if x == target {
                        assert(x == column_of(finals[c]));
                    } else {
                        assert(!(value_at(row_of(cols, vs), x) is Missing));
                        let i = choose|i: int|
                            0 <= i < under.len() && x == column_of(#[trigger] under[i]);
                        assert(i != c);
                        assert(x == column_of(finals[i]));
                    }
                }
            }
            assert(row_has(finals, full, next));
            assert(said_hold(said, g.env, read, vs));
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
        after,
        nothing,
        any,
    );
}

/// The maps of `collect()` leave a row that says what the functions of the list say.
proof fn lemma_joined_said(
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
        no_sum(worths),
        0 <= c < names.len(),
        names[c] == field,
        under == names.update(c, scratch),
        worths.len() == names.len(),
        worths[c] == Worth::Collected(field, limit, separator),
        forall|i: int| 0 <= i < names.len() && i != c ==> !((#[trigger] worths[i]) is Count),
        said.len() == names.len(),
        said[c] == says_texts(field, limit),
        forall|i: int| 0 <= i < names.len() && i != c ==> #[trigger] said[i] == said_by(worths[i]),
    ensures
        forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
            #![trigger said_hold(said, g.env, read, values), listed_said(names, worths)(g, read, row)]
            said_hold(said, g.env, read, values) && row_has(
                under.update(c, field),
                joined(values, c, separator),
                row,
            ) ==> listed_said(names, worths)(g, read, row),
{
    reveal(no_sum);
    assert(under.update(c, field) =~= names);
    assert forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
        #![trigger said_hold(said, g.env, read, values), listed_said(names, worths)(g, read, row)]
        said_hold(said, g.env, read, values) && row_has(
            under.update(c, field),
            joined(values, c, separator),
            row,
        ) implies listed_said(names, worths)(g, read, row) by {
        let full = joined(values, c, separator);
        assert(said[c](g.env, read, values[c]));
        let kept = choose|kept: Seq<Text>| #[trigger]
            aggregates::collected(read, field, limit, kept) && values[c] == texts_listed(kept);
        lemma_put_together(kept, separator);
        assert forall|i: int| 0 <= i < names.len() implies said_by(#[trigger] worths[i])(
            g.env,
            read,
            full[i],
        ) by {
            if i == c {
                assert(aggregates::collected(read, field, limit, kept));
            } else {
                assert(said[i](g.env, read, values[i]));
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
        assert(stands(names, shown_all(g.env, read, full), row));
    }
}

/// The same of `collect()` alone.
pub(super) proof fn lemma_joined_for_alone(
    said: Seq<Said>,
    names: Seq<Text>,
    under: Seq<Text>,
    w: Worth,
    scratch: Text,
    field: Text,
    separator: Text,
)
    requires
        names == seq![field],
        under == seq![scratch],
        w == Worth::Collected(field, COLLECTED_MOST as nat, separator),
        said == seq![says_texts(field, COLLECTED_MOST as nat)],
    ensures
        forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
            #![trigger said_hold(said, g.env, read, values), listed_said(names, seq![w])(g, read, row)]
            said_hold(said, g.env, read, values) && row_has(
                under.update(0, field),
                joined(values, 0, separator),
                row,
            ) ==> listed_said(names, seq![w])(g, read, row),
{
    reveal(no_sum);
    assert(under =~= names.update(0, scratch));
    lemma_joined_said(
        names,
        under,
        said,
        seq![w],
        0,
        scratch,
        field,
        separator,
        COLLECTED_MOST as nat,
    );
}

/// The row of a list with a count, before the counts of no events are taken out.
pub(super) open spec fn counted_said(names: Seq<Text>, rows: Text, worths: Seq<Worth>) -> Holds {
    |g: Ground, read: Events, row: Record|
        exists|mine: Seq<Value>| #[trigger] of_grouped(names, rows, worths, g, read, row, mine)
}

/// The maps of `collect()` leave the row that the counts are taken out of.
pub(super) proof fn lemma_joined_for_counted(
    names: Seq<Text>,
    under: Seq<Text>,
    said: Seq<Said>,
    rows: Text,
    worths: Seq<Worth>,
    c: int,
    scratch: Text,
    field: Text,
    separator: Text,
    limit: nat,
)
    requires
        no_sum(worths),
        0 <= c < names.len(),
        names[c] == field,
        under == names.update(c, scratch).push(rows),
        worths.len() == names.len(),
        worths[c] == Worth::Collected(field, limit, separator),
        said.len() == names.len() + 1,
        said[c] == says_texts(field, limit),
        said[names.len() as int] == says_all(),
        forall|i: int| 0 <= i < names.len() && i != c ==> #[trigger] said[i] == said_by(worths[i]),
    ensures
        forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
            #![trigger said_hold(said, g.env, read, values), counted_said(names, rows, worths)(g, read, row)]
            said_hold(said, g.env, read, values) && row_has(
                under.update(c, field),
                joined(values, c, separator),
                row,
            ) ==> counted_said(names, rows, worths)(g, read, row),
{
    let n = names.len() as int;
    let finals = under.update(c, field);
    assert(finals =~= names.push(rows));
    assert forall|g: Ground, read: Events, values: Seq<Value>, row: Record|
        #![trigger said_hold(said, g.env, read, values), counted_said(names, rows, worths)(g, read, row)]
        said_hold(said, g.env, read, values) && row_has(
            under.update(c, field),
            joined(values, c, separator),
            row,
        ) implies counted_said(names, rows, worths)(g, read, row) by {
        let full = joined(values, c, separator);
        let mine = full.take(n);
        assert(said[c](g.env, read, values[c]));
        let kept = choose|kept: Seq<Text>| #[trigger]
            aggregates::collected(read, field, limit, kept) && values[c] == texts_listed(kept);
        lemma_put_together(kept, separator);
        assert forall|i: int| 0 <= i < n implies value_at(row, column_of(#[trigger] names[i]))
            == mine[i] && holds(row, column_of(names[i])) by {
            assert(finals[i] == names[i]);
        }
        assert forall|i: int| 0 <= i < n implies said_by(#[trigger] worths[i])(
            g.env,
            read,
            mine[i],
        ) by {
            if i == c {
                assert(aggregates::collected(read, field, limit, kept));
            } else {
                assert(said[i](g.env, read, values[i]));
                assert(said[i] == said_by(worths[i]));
            }
        }
        assert(finals[n] == rows);
        assert(said[n](g.env, read, values[n]));
        assert(holds(row, column_of(rows)) && value_at(row, column_of(rows)) == full[n]);
        assert forall|x: Text| #[trigger]
            value_at(row, x) is Missing || x == column_of(rows) || exists|i: int|
                0 <= i < names.len() && x == column_of(#[trigger] names[i]) by {
            if !(value_at(row, x) is Missing) && x != column_of(rows) {
                let i = choose|i: int|
                    0 <= i < finals.len() && x == column_of(#[trigger] finals[i]);
                assert(finals[i] == names[i]);
            }
        }
        assert(of_grouped(names, rows, worths, g, read, row, mine));
    }
}

/// The same in a list of functions, whose `group` has a row also of no events.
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
        no_sum(worths),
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
    let last = listed_said(names, worths);
    lemma_joined_said(names, under, said, worths, c, scratch, field, separator, limit);
    assert(under.update(c, field) =~= names);
    assert(under[c] == scratch);
    assert(scratch.len() > 0);
    lemma_collected_folded(
        node,
        placed,
        mapped,
        again,
        dropped,
        set,
        drop,
        plans,
        s,
        may,
        of_none,
        last,
        under,
        said,
        c,
        scratch,
        field,
        |e: Env, v: Value| put_together(v, separator),
        |v: Value| true,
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

/// The one row of a `group` that lists the texts of `collect()`, as the two `map`s leave it,
/// is what `collect()` as a stage gives.
pub(super) proof fn lemma_collected_alone_flows(
    j: formal::Json,
    plans: Names,
    s: flow::Shape,
    may: flow::May,
    t: flow::Shape,
    reading: Reading,
    name: Text,
    w: Worth,
)
    requires
        folded(j, plans, s, may, a_row_of_none(), listed_said(seq![name], seq![w])),
        name.len() > 0,
        w is Collected,
        reads_as_column(reading, name, w),
        t.cols == sets_in(gathered(), typed(seq![name], seq![w])),
        t.by == by_keys(Seq::empty(), false),
        forall|g: Ground, row: Record| #[trigger] (t.also)(g, row),
    ensures
        flow::flows(j, plans, t, flow::behind(may, alone(reading))),
{
    let of_none = a_row_of_none();
    let names = seq![name];
    let worths = seq![w];
    let holds = listed_said(names, worths);
    let to = typed(names, worths);
    assert(names[0] == name && worths[0] == w);
    assert forall|g: Ground, read: Events, row: Record|
        #![trigger read_from(g, s, read), holds(g, read, row)]
        (read.len() > 0 || of_none(g.env)) && read_from(g, s, read) && holds(
            g,
            read,
            row,
        ) implies fit(g, t, row) && (reading.gives)(
        rows_asked(g),
        read,
        seq![row_event(g, t, row)],
    ) by {
        let values = choose|values: Seq<Value>|
            #![trigger shown_all(g.env, read, values)]
            values.len() == names.len() && stands(names, shown_all(g.env, read, values), row)
                && forall|i: int|
                0 <= i < names.len() ==> said_by(#[trigger] worths[i])(g.env, read, values[i]);
        let q = rows_asked(g);
        let v = values[0];
        assert(said_by(worths[0])(q.env, read, v));
        lemma_column_gives(w, name, q, read, v);
        assert(!none_rows(g.env, read));
        let made = shown_all(g.env, read, values);
        assert(made =~= seq![v]);
        assert(headed(to, names));
        assert(own_names(names));
        lemma_list_row(g, t, names, to, made, row);
        let event = row_event(g, t, row);
        assert(event(names[0]) == v);
        assert(event =~= only_field(name, v)) by {
            assert forall|n: Text| #[trigger] event(n) == only_field(name, v)(n) by {
                if n != name {
                    assert(!names.contains(n));
                }
            }
        }
        assert(part(q.env, read, name, v) =~= seq![event]);
        assert((t.also)(g, row));
    }
    assert forall|g: Ground| !of_none(g.env) implies #[trigger] (reading.gives)(
        rows_asked(g),
        Seq::empty(),
        Seq::empty(),
    ) by {
        let q = rows_asked(g);
        let none = Seq::<Event>::empty();
        let kept = Seq::<Text>::empty();
        assert(aggregates::collected(none, name, w->Collected_1, kept)) by {
            assert forall|x: Text| !#[trigger] aggregates::held(none, name, x) by {}
        }
        lemma_column_gives(w, name, q, none, Value::Missing);
    }
    lemma_folds_flows(j, plans, s, may, of_none, holds, t, reading);
}

} // verus!
