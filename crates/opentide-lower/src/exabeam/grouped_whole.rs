//! All that the lowering of a group makes, as one step of a search.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use opentide_exabeam::statements::{Selected, Statement};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Table, Tuple, as_map};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Record, Value, in_order, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::given::{
    How, May, all_in_order, given, is_below, is_read, knows, lemma_given_step, lemma_part_is_below,
    lowers, place_of, row_alone, rows_of, setting, steps, then,
};
#[cfg(verus_keep_ghost)]
use super::grouped_columns::are_counted;
#[cfg(verus_keep_ghost)]
use super::grouped_columns::{all_keys, is_listed, listed_names, names_apart};
#[cfg(verus_keep_ghost)]
use super::grouped_made::{
    are_plain, has_want, is_extended, is_result_row, lemma_all_wanted, lemma_map_runs,
    lemma_projected_row, lemma_sort_name, out_named, set_reads, set_values, sort_name,
};
#[cfg(verus_keep_ghost)]
use super::grouped_runs::{are_aggregates, is_run, lemma_group_runs};
#[cfg(verus_keep_ghost)]
use super::grouped_shown::{is_shape, lemma_counted_apart};
#[cfg(verus_keep_ghost)]
use super::grouped_sorted::{holds_sorted, is_sorter};
#[cfg(verus_keep_ghost)]
use super::grouped_step::*;
#[cfg(verus_keep_ghost)]
use super::grouped_told::{apart, is_group_of, reads_fields};
#[cfg(verus_keep_ghost)]
use super::meaning::{Asked, Named, lower, starts, value_of};
#[cfg(verus_keep_ghost)]
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use super::results::{self, Known, Row, Setting, asked_names};
#[cfg(verus_keep_ghost)]
use super::select::{Listed, none_beside, projected};
#[cfg(verus_keep_ghost)]
use super::select_node_told::{lemma_names_hidden, renamed, same_but_names};
#[cfg(verus_keep_ghost)]
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{dressed, each, each_pair, lemma_dressed_plan, says_plan};

verus! {

/// What the lowering has of a `GROUP-BY` or a `DISTINCT` once it has made it.
pub ghost struct Made {
    /// The keys of the group.
    pub keys: Seq<Named>,
    /// The names of its functions.
    pub counted: Seq<Seq<char>>,
    /// Its functions, as made.
    pub aggs: Seq<formal::Json>,
    /// The columns of the result that show a key.
    pub out: Seq<Listed>,
    /// What a `map` sets for them.
    pub base: Seq<(String, Term)>,
    /// What each of those is to have.
    pub wants: Seq<spec_fn(Asked) -> Value>,
    /// The columns that stay for them.
    pub keep0: Seq<String>,
    /// All that is set, with what is carried for the order.
    pub set: Seq<(String, Term)>,
    /// All that stays.
    pub keep: Seq<String>,
    /// The `group`.
    pub grouped: formal::Json,
    /// What the lowering has at the end: the group, or a `map` over it.
    pub plan: formal::Json,
    /// What `ORDER-BY` sorts by.
    pub by: Seq<Named>,
}

/// Whether the plan is the `map` over the group that is written as `node`.
pub open spec fn is_map_over(made: Made, node: formal::Json) -> bool {
    &&& is_node(
        node,
        "map"@,
        seq![("input"@, made.grouped), ("set"@, each_pair(made.set)), ("keep"@, each(made.keep))],
    )
    &&& dressed(made.plan, node)
}

/// Whether what is made of the rows of `input` is what its parts say.
pub open spec fn is_made(
    of: Lower<'_, '_>,
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
    input: formal::Json,
    made: Made,
) -> bool {
    &&& forall|p: means::Plan| #[trigger]
        says_plan(made.grouped, p) ==> is_group_of(
            p,
            input,
            statement.group is None,
            made.keys,
            made.aggs,
        )
    &&& apart(made.keys)
    &&& results::groups(statement) || reads_fields(columns) ==> made.keys == results::keys_of(
        q,
        statement,
        columns,
    )
    &&& are_aggregates(q, made.keys, columns, made.counted, made.aggs)
    &&& names_apart(listed_names(made.out))
    &&& all_keys(q, made.keys, columns) ==> is_listed(
        q,
        made.keys,
        columns,
        columns.len() as int,
        listed_names(made.out),
    )
    &&& projected(
        of,
        made.out,
        none_beside(made.out.len()),
        made.out.len() as int,
        made.base,
        made.wants,
        made.keep0,
    )
    &&& is_extended(of, made.base, made.set, made.by.len() as int)
    &&& made.keep.len() == made.keep0.len() + made.counted.len()
    &&& forall|j: int| 0 <= j < made.keep0.len() ==> (#[trigger] made.keep[j])@ == made.keep0[j]@
    &&& forall|n: int|
        0 <= n < made.counted.len() ==> (#[trigger] made.keep[made.keep0.len() + n])@
            == made.counted[n]
    &&& {
        ||| made.plan == made.grouped && statement.group is None && made.set.len() == 0
        ||| exists|node: formal::Json| #[trigger] is_map_over(made, node)
    }
    &&& made.by.len() == results::order_fields(statement).len()
    &&& forall|n: int|
        0 <= n < made.by.len() ==> is_sorter(
            of,
            q,
            made.keys,
            listed_names(made.out),
            made.counted,
            results::order_fields(statement)[n].0@,
            n as nat,
            #[trigger] made.by[n],
            made.set,
        )
}

/// What a statement needs for its groups to be read: what it lists, and that a page
/// says what it means.
pub open spec fn is_plainly_grouped(
    q: Asked,
    statement: Statement,
    columns: Seq<Selected>,
) -> bool {
    &&& results::listed_columns(statement) == Some(columns)
    &&& results::groups(statement) || (statement.select matches Some(select) && select.distinct)
    &&& !results::clash(q, columns)
    &&& !results::has_own_name(q, columns)
    &&& results::groups(statement) ==> results::groups_plainly(q, statement, columns)
    &&& !results::groups(statement) ==> !results::shows_all(columns)
}

/// Whether these may be the rows of such a statement, also once a box has been asked
/// what the columns that no page names are called. `by` sorts them.
pub open spec fn selects(
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    by: Seq<Named>,
    before: Seq<Row>,
    rows: Seq<Row>,
) -> bool {
    forall|others: Seq<Row>| #[trigger]
        renamed(s.env, by, rows, others) ==> results::is_selected(
            s,
            k,
            statement,
            columns,
            Seq::empty(),
            before,
            others,
        )
}

/// The rows of the groups, as they are made and as such a box leaves them, are what the
/// statement may select.
proof fn lemma_renamed_selected(
    of: Lower<'_, '_>,
    s: Setting,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    before: Seq<Row>,
    keys: Seq<Named>,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    groups: Seq<opentide_semantics::keys::Group>,
    said: Seq<Seq<Value>>,
    shown: Seq<Seq<Value>>,
    grows: Table,
    base: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    by: Seq<Named>,
    after: Table,
)
    requires
        results::groups(statement) || (statement.select matches Some(select) && select.distinct),
        !results::groups(statement) ==> !results::shows_all(columns),
        keys == results::keys_of(asked_names(k), statement, columns),
        is_shape(asked_names(k), keys, columns, out, counted),
        forall|j: int, n: int|
            0 <= j < keys.len() && 0 <= n < counted.len() ==> lower((#[trigger] keys[j]).name)
                != lower(#[trigger] counted[n]),
        are_counted(counted),
        are_plain(out),
        is_run(
            s,
            k,
            statement.group is None,
            columns,
            keys,
            counted,
            before,
            groups,
            said,
            shown,
            grows,
        ),
        after.len() == grows.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_result_row(
                s.env,
                out,
                counted,
                #[trigger] said[g],
                grows[g].row,
                after[g].row,
            ) && holds_sorted(of, s.env, set, base.len() as int, grows[g].row, after[g].row),
        is_extended(of, base, set, by.len() as int),
        forall|p: int, n: nat|
            0 <= p < base.len() ==> (#[trigger] set[p]).0@ != #[trigger] sort_name(n),
        by.len() == results::order_fields(statement).len(),
        forall|n: int|
            0 <= n < by.len() ==> is_sorter(
                of,
                asked_names(k),
                keys,
                out,
                counted,
                results::order_fields(statement)[n].0@,
                n as nat,
                #[trigger] by[n],
                set,
            ),
    ensures
        selects(s, k, statement, columns, by, before, rows_of(s.env, by, after)),
{
    let rows = rows_of(s.env, by, after);
    assert forall|others: Seq<Row>| #[trigger]
        renamed(s.env, by, rows, others) implies results::is_selected(
        s,
        k,
        statement,
        columns,
        Seq::empty(),
        before,
        others,
    ) by {
        assert(groups.len() == grows.len());
        let left = Seq::new(after.len(), |g: int| Tuple { row: others[g].row, ..after[g] });
        assert forall|g: int| 0 <= g < groups.len() implies is_result_row(
            s.env,
            out,
            counted,
            #[trigger] said[g],
            grows[g].row,
            left[g].row,
        ) && holds_sorted(of, s.env, set, base.len() as int, grows[g].row, left[g].row) by {
            assert(rows[g].row == after[g].row);
            assert(same_but_names(rows[g].row, others[g].row));
            assert(in_order(others[g].row));
            lemma_renamed_result(
                of,
                s.env,
                out,
                counted,
                said[g],
                grows[g].row,
                after[g].row,
                others[g].row,
                base.len() as int,
                base,
                set,
                by.len() as int,
            );
        }
        lemma_selected(
            of,
            s,
            k,
            statement,
            columns,
            before,
            keys,
            out,
            counted,
            groups,
            said,
            shown,
            grows,
            base,
            set,
            by,
            left,
        );
        assert(rows_of(s.env, by, left) =~= others) by {
            assert forall|g: int| 0 <= g < others.len() implies rows_of(s.env, by, left)[g]
                == #[trigger] others[g] by {
                assert(others[g].place == place_of(s.env, by, others[g].row));
            }
        }
    }
}

/// The column that a box of names sets is no other of the row of a result.
proof fn lemma_renamed_result(
    of: Lower<'_, '_>,
    e: Env,
    out: Seq<(Seq<char>, Named)>,
    counted: Seq<Seq<char>>,
    said: Seq<Value>,
    grouped: Record,
    after: Record,
    left: Record,
    base: int,
    prefix: Seq<(String, Term)>,
    set: Seq<(String, Term)>,
    n: int,
)
    requires
        are_plain(out),
        are_counted(counted),
        is_result_row(e, out, counted, said, grouped, after),
        holds_sorted(of, e, set, base, grouped, after),
        same_but_names(after, left),
        in_order(left),
        is_extended(of, prefix, set, n),
        prefix.len() == base,
    ensures
        is_result_row(e, out, counted, said, grouped, left),
        holds_sorted(of, e, set, base, grouped, left),
{
    reveal_strlit("$");
    reveal_strlit("$f");
    reveal_strlit("$names");
    assert forall|i: int| 0 <= i < out.len() implies as_map(left).contains_key(
        (#[trigger] out[i]).0,
    ) && one(as_map(left)[out[i].0]) == value_of(row_alone(e, grouped), out[i].1) by {
        assert(out[i].0 != "$names"@) by {
            assert(!starts(out[i].0, "$"@));
            assert("$names"@.take(1) =~= "$"@);
        }
        assert(results::same_at(after, left, out[i].0));
    }
    assert forall|n: int| 0 <= n < counted.len() implies as_map(left).contains_key(
        #[trigger] counted[n],
    ) && as_map(left)[counted[n]] == said[n] by {
        assert(counted[n] != "$names"@) by {
            if counted[n] == "$names"@ {
                assert("$names"@.take(1) =~= "$"@);
                assert(starts(counted[n], "$f"@));
                assert("$names"@.take(2)[1] == 'n');
            }
        }
        assert(results::same_at(after, left, counted[n]));
    }
    assert forall|name: Seq<char>| #[trigger]
        as_map(left).contains_key(name) implies results::hidden(name) || out_named(out, name)
        || counted.contains(name) by {
        if name == "$names"@ {
            lemma_names_hidden();
        } else {
            assert(results::same_at(after, left, name));
            assert(as_map(after).contains_key(name));
        }
    }
    assert forall|p: int, from: Named|
        base <= p < set.len() && #[trigger] set_reads(of, set[p].1, from) implies as_map(
        left,
    ).contains_key(set[p].0@) && one(as_map(left)[set[p].0@]) == value_of(
        row_alone(e, grouped),
        from,
    ) by {
        assert(has_want(of, set[p].1));
        let j = choose|j: nat| j < n && set[p].0@ == #[trigger] sort_name(j);
        assert(set[p].0@[1] == 's');
        assert("$names"@[1] == 'n');
        assert(results::same_at(after, left, set[p].0@));
    }
}

/// Wherever it is read, what is made gives rows of those of the input that the
/// statement may select.
pub(super) proof fn lemma_grouped_step(
    of: Lower<'_, '_>,
    how: How,
    w: World,
    at: Scope,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    input: formal::Json,
    by_in: Seq<Named>,
    made: Made,
    p: means::Plan,
) -> (found: (means::Plan, Scope))
    requires
        lowers(of, how),
        is_read(how, w, at),
        knows(*of.shown, k),
        is_plainly_grouped(asked_names(k), statement, columns),
        results::groups(statement) || reads_fields(columns),
        is_made(of, asked_names(k), statement, columns, input, made),
        says_plan(made.plan, p),
    ensures
        says_plan(input, found.0),
        is_below(how, w, at, how, w, found.1),
        steps(
            (p, w, at),
            (found.0, w, found.1),
            by_in,
            made.by,
            setting(how, w, at),
            |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                selects(s, k, statement, columns, made.by, before, rows),
        ),
{
    let q = asked_names(k);
    let once = statement.group is None;
    let s = setting(how, w, at);
    let named = listed_names(made.out);
    let step = |s: Setting, before: Seq<Row>, rows: Seq<Row>|
        selects(s, k, statement, columns, made.by, before, rows);
    lemma_part_is_below(how, w, at, 0);
    if made.plan == made.grouped && statement.group is None && made.set.len() == 0 {
        assert(is_group_of(p, input, once, made.keys, made.aggs));
        let below = at.part(0);
        let inner = *p->Group_input;
        if let Ok(rows) = table(w, inner, below) {
            if all_in_order(rows) {
                let (grows, groups, said, shown) = lemma_group_runs(
                    w,
                    p,
                    at,
                    input,
                    rows,
                    by_in,
                    s,
                    k,
                    once,
                    columns,
                    made.keys,
                    made.counted,
                    made.aggs,
                );
                let before = rows_of(w.env, by_in, rows);
                if true {
                    lemma_shape(q, statement, columns, made.keys, named, made.counted, made.aggs);
                    assert(made.base =~= Seq::<(String, Term)>::empty()) by {
                        assert(made.set.take(made.base.len() as int) =~= made.base);
                    }
                    assert(is_extended(of, made.base, made.set, made.by.len() as int));
                    assert forall|g: int| 0 <= g < groups.len() implies is_result_row(
                        s.env,
                        named,
                        made.counted,
                        #[trigger] said[g],
                        grows[g].row,
                        grows[g].row,
                    ) && holds_sorted(
                        of,
                        s.env,
                        made.set,
                        made.base.len() as int,
                        grows[g].row,
                        grows[g].row,
                    ) by {
                        lemma_rows_of_groups(
                            s,
                            k,
                            once,
                            columns,
                            made.keys,
                            named,
                            made.counted,
                            before,
                            groups,
                            said,
                            shown,
                            grows,
                            g,
                        );
                        lemma_plain_row(
                            of,
                            s.env,
                            q,
                            statement,
                            columns,
                            made.keys,
                            made.out,
                            made.counted,
                            made.wants,
                            made.keep0,
                            shown[g],
                            said[g],
                            grows[g].row,
                        );
                    }
                    lemma_renamed_selected(
                        of,
                        s,
                        k,
                        statement,
                        columns,
                        before,
                        made.keys,
                        named,
                        made.counted,
                        groups,
                        said,
                        shown,
                        grows,
                        made.base,
                        made.set,
                        made.by,
                        grows,
                    );
                }
                assert(step(s, before, rows_of(w.env, made.by, grows)));
            }
        }
        (inner, below)
    } else {
        let node = choose|node: formal::Json| #[trigger] is_map_over(made, node);
        lemma_dressed_plan(made.plan, node, p);
        lemma_all_wanted(
            of,
            made.out,
            none_beside(made.out.len()),
            made.base,
            made.wants,
            made.keep0,
            made.set,
            made.by.len() as int,
        );
        lemma_map_runs(of, how, w, at, k, p, node, made.grouped, made.set, made.keep);
        let over_group = *p->Map_input;
        assert(is_group_of(over_group, input, once, made.keys, made.aggs));
        lemma_part_is_below(how, w, at.part(0), 0);
        let below = at.part(0).part(0);
        let inner = *over_group->Group_input;
        if let Ok(rows) = table(w, inner, below) {
            if all_in_order(rows) {
                let (grows, groups, said, shown) = lemma_group_runs(
                    w,
                    over_group,
                    at.part(0),
                    input,
                    rows,
                    by_in,
                    s,
                    k,
                    once,
                    columns,
                    made.keys,
                    made.counted,
                    made.aggs,
                );
                let ps = p->Map_set;
                let kp = p->Map_keep;
                let drop = p->Map_drop;
                let values = set_values(w, ps, at);
                let after = grows.map_values(
                    |t: Tuple|
                        Tuple {
                            row: crate::told::rows::set_on(t.row, ps, kp, drop, values(t.row)),
                            ..t
                        },
                );
                assert(table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(after));
                let before = rows_of(w.env, by_in, rows);
                assert(all_in_order(after)) by {
                    assert forall|g: int|
                        0 <= g < after.len() implies opentide_semantics::value::in_order(
                        (#[trigger] after[g]).row,
                    ) by {
                        let row = grows[g].row;
                        assert(opentide_semantics::value::in_order(grows[g].row));
                        lemma_set_in_order(row, ps, kp->0, drop, values(row));
                    }
                }
                if true {
                    lemma_shape(q, statement, columns, made.keys, named, made.counted, made.aggs);
                    assert forall|g: int| 0 <= g < groups.len() implies is_result_row(
                        s.env,
                        named,
                        made.counted,
                        #[trigger] said[g],
                        grows[g].row,
                        after[g].row,
                    ) && holds_sorted(
                        of,
                        s.env,
                        made.set,
                        made.base.len() as int,
                        grows[g].row,
                        after[g].row,
                    ) by {
                        lemma_rows_of_groups(
                            s,
                            k,
                            once,
                            columns,
                            made.keys,
                            named,
                            made.counted,
                            before,
                            groups,
                            said,
                            shown,
                            grows,
                            g,
                        );
                        let grouped = grows[g].row;
                        let there = results::asked(s, k, grouped);
                        assert(opentide_semantics::value::in_order(grows[g].row));
                        assert forall|e: int|
                            0 <= e < made.out.len() && (
                            #[trigger] made.out[e]).from.means().unsaid is None implies as_map(
                            grouped,
                        ).contains_key(made.out[e].from.means().name) by {
                            assert(named[e].1 == made.out[e].from.means());
                            lemma_from_key(
                                q,
                                made.keys,
                                columns,
                                named,
                                made.counted,
                                shown[g],
                                grouped,
                                e,
                            );
                        }
                        assert forall|e: int|
                            0 <= e < made.out.len() && (
                            #[trigger] made.out[e]).from.means().unsaid is None implies made.out[e].from.means().other is None by {
                            assert(named[e].1 == made.out[e].from.means());
                            lemma_from_key(
                                q,
                                made.keys,
                                columns,
                                named,
                                made.counted,
                                shown[g],
                                grouped,
                                e,
                            );
                        }
                        lemma_counted_apart(q, made.keys, columns, named, made.counted);
                        assert forall|e: int, n: int|
                            0 <= e < made.out.len() && 0 <= n < made.counted.len() implies (
                        #[trigger] made.out[e]).name@ != #[trigger] made.counted[n] by {
                            assert(named[e].0 == made.out[e].name@);
                            assert(lower(named[e].0) != lower(made.counted[n]));
                        }
                        assert forall|i: int, want: spec_fn(Asked) -> Value|
                            0 <= i < made.set.len() && #[trigger] super::select::is_set(
                                of,
                                made.set[i].1,
                                want,
                            ) implies one(values(grouped)[i]) == want(there) by {}
                        lemma_projected_row(
                            of,
                            there,
                            made.out,
                            made.base,
                            made.wants,
                            made.keep0,
                            made.set,
                            made.by.len() as int,
                            made.keep,
                            made.counted,
                            said[g],
                            grouped,
                            ps,
                            kp->0,
                            drop,
                            values(grouped),
                        );
                        assert(after[g].row == crate::told::rows::set_on(
                            grouped,
                            ps,
                            kp,
                            drop,
                            values(grouped),
                        ));
                    }
                    assert forall|p: int, n: nat| 0 <= p < made.base.len() implies (
                    #[trigger] made.set[p]).0@ != #[trigger] sort_name(n) by {
                        lemma_base_plain(of, made.out, made.base, made.wants, made.keep0, p);
                        assert(made.set.take(made.base.len() as int)[p] == made.set[p]);
                        lemma_sort_name(n);
                    }
                    lemma_renamed_selected(
                        of,
                        s,
                        k,
                        statement,
                        columns,
                        before,
                        made.keys,
                        named,
                        made.counted,
                        groups,
                        said,
                        shown,
                        grows,
                        made.base,
                        made.set,
                        made.by,
                        after,
                    );
                }
                assert(step(s, before, rows_of(w.env, made.by, after)));
            }
        }
        (inner, below)
    }
}

/// What is set for the columns of the result has the name of one of them.
pub(super) proof fn lemma_base_plain(
    of: Lower<'_, '_>,
    out: Seq<Listed>,
    base: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Seq<String>,
    p: int,
)
    requires
        projected(of, out, none_beside(out.len()), out.len() as int, base, wants, keep),
        are_plain(listed_names(out)),
        0 <= p < base.len(),
    ensures
        !starts(base[p].0@, "$"@),
{
    assert(super::select::is_set(of, base[p].1, wants[p]));
    let k = choose|k: int|
        0 <= k < out.len() && base[p].0@ == (#[trigger] out[k]).name@ && wants[p]
            == super::select::column_want(out[k], none_beside(out.len())[k]);
    assert(listed_names(out)[k].0 == out[k].name@);
}

/// A row that a `map` with a `keep` makes has its names in order.
pub(super) proof fn lemma_set_in_order(
    row: Record,
    set: Seq<(Seq<char>, means::Term)>,
    keep: means::Naming,
    drop: means::Naming,
    values: Seq<Value>,
)
    requires
        opentide_semantics::value::in_order(row),
        keep.like.len() == 0,
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        opentide_semantics::value::in_order(
            crate::told::rows::set_on(row, set, Some(keep), drop, values),
        ),
{
    let gone = crate::told::applied::not_listed(keep);
    crate::told::applied::lemma_staying_less(row, keep, drop);
    crate::told::applied::lemma_less_over(row, Seq::empty(), gone);
    crate::told::applied::lemma_over_in_order(
        crate::told::applied::less(row, gone),
        Seq::new(set.len(), |k: int| (set[k].0, values[k])),
    );
}

/// What is made of a plan gives, wherever that is read, rows that the statement may
/// select, sorted as `ORDER-BY` asks.
pub proof fn lemma_grouped(
    of: Lower<'_, '_>,
    how: How,
    by_in: Seq<Named>,
    may: May,
    k: Known,
    statement: Statement,
    columns: Seq<Selected>,
    input: formal::Json,
    made: Made,
)
    requires
        given(input, how, by_in, may),
        lowers(of, how),
        knows(*of.shown, k),
        is_plainly_grouped(asked_names(k), statement, columns),
        results::groups(statement) || reads_fields(columns),
        is_made(of, asked_names(k), statement, columns, input, made),
    ensures
        given(
            made.plan,
            how,
            made.by,
            then(
                may,
                |s: Setting, before: Seq<Row>, rows: Seq<Row>|
                    selects(s, k, statement, columns, made.by, before, rows),
            ),
        ),
{
    let step = |s: Setting, before: Seq<Row>, rows: Seq<Row>|
        selects(s, k, statement, columns, made.by, before, rows);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(made.plan, p), is_read(how, w, at)]
        says_plan(made.plan, p) && is_read(how, w, at) implies exists|q: means::Plan, below: Scope|
        says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
            (p, w, at),
            (q, w, below),
            by_in,
            made.by,
            setting(how, w, at),
            step,
        ) by {
        let (q, below) = lemma_grouped_step(
            of,
            how,
            w,
            at,
            k,
            statement,
            columns,
            input,
            by_in,
            made,
            p,
        );
        assert(steps((p, w, at), (q, w, below), by_in, made.by, setting(how, w, at), step));
    }
    lemma_given_step(input, made.plan, how, by_in, made.by, may, step);
}

} // verus!
