//! What the queries of a `join` and a `union` give, and that a `union` has the rows of each.
//!
//! [`given_by`] is what a plan gives that has the columns of a query under their new names:
//! the rows of a table that the query may give, each at its place. `join_told` starts from it
//! too.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Branch, Start};
use opentide_semantics::canonical::get;
use opentide_semantics::env::{Scope, Stop, Table as Tuples};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::{lemma_listed, lemma_over};
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::module as means;
use opentide_semantics::nodes::staying;
use opentide_semantics::value::{
    Record, Text, Value, holds, lemma_one_is_settled, one, place, value_at,
};
use vstd::prelude::*;

use super::flows::{
    Hunting, Knows, Ordering, carried, carries, flow_of, flows, found_at, hunted, is_ours,
    is_plain, lemma_flows_at, lemma_made, lemma_placed, mapped_by, neat, neat_key, new_table,
    nth_name, orders, plain, rank_of, starts, ways_of,
};
use super::found_told::taken_read;
use super::meaning::combine::{
    given_names, given_value, gives_at, gives_row, is_row, union_of, united,
};
use super::meaning::{
    Flow, Hunted, all_given, cell, is_new, pipeline, place_of, seen, some_tables,
};
use super::order_told::{copies_key, holds_key, keeps_key, key_seen, lemma_rank_settled, stays};
use super::rows_told::commands::{is_copy, keep_index, key_value};
use super::rows_told::{
    carried_into, kept_only, key_copied, key_count, key_name, lemma_dotless, lemma_made_set,
    lemma_made_unset, lemma_nth, lemma_nth_key, lemma_rows_map, made_of, names_set, none,
    set_record, terms_worth, texts_of,
};
use super::whole::{from_query, from_start};
use crate::form::{Order, Plan, Term, Value as _};
use crate::made::nodes::{is_node, lemma_union_says, plans_say};
use crate::made::{Reads as _, dressed, each, each_pair, lemma_dressed_plan, says_plan};
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::windowed::{input_at, lemma_union_rows};
use crate::told::worth;

verus! {

// ---- The table of one query
/// Whether each name is one that a command may give a column.
pub open spec fn all_plain(names: Seq<Text>) -> bool {
    forall|i: int| 0 <= i < names.len() ==> is_plain(#[trigger] names[i])
}

/// Whether the rows of a table are what a query gives of the rows of its table, each at its
/// place. A column that the query gives is there in each, also where it has no value: its name
/// is then never read as a part of another column.
pub open spec fn gives_rows(s: Hunted, of: Branch, sub: Flow, f: Flow) -> bool {
    &&& f.rows.len() == sub.rows.len()
    &&& forall|r: int|
        0 <= r < f.rows.len() ==> gives_row(s, of, sub, r, (#[trigger] f.rows[r]).cols)
    &&& forall|r: int, j: int|
        0 <= r < f.rows.len() && 0 <= j < of.columns@.len() ==> holds(
            (#[trigger] f.rows[r]).cols,
            #[trigger] given_names(of)[j],
        )
}

/// Whether the rows of a table stand by what those of another do.
pub open spec fn stands_as(sub: Flow, f: Flow) -> bool {
    &&& f.ways == sub.ways
    &&& f.rows.len() == sub.rows.len()
    &&& forall|r: int| 0 <= r < f.rows.len() ==> (#[trigger] f.rows[r]).rank == sub.rows[r].rank
}

/// What a query of a `join` or a `union` may give, in the order of its table where that is
/// asked for.
pub open spec fn given_by(of: Branch, ordered: bool) -> spec_fn(Hunted, Flow) -> bool {
    |s: Hunted, f: Flow|
        exists|sub: Flow| #[trigger]
            pipeline(s, of.hunt, false, sub) && gives_rows(s, of, sub, f) && (ordered ==> stands_as(
                sub,
                f,
            ))
}

/// What is known of the table of a query that carries its order.
pub open spec fn with_carried(of: Knows) -> Knows {
    Knows { keys: Ordering::By(carried(of.keys)), ..of }
}

/// Whether a plan gives the rows of a query, and an order reads the one that they are in, for
/// a `join`, where that is asked for: not by one that takes every match. `names` are the
/// query's columns, where those of the order are beside them.
pub open spec fn is_ranked(
    plan: Plan,
    order: Order,
    names: Option<Vec<String>>,
    plans: Names,
    hunting: Hunting,
    of: Branch,
    ordered: bool,
) -> bool {
    &&& names matches Some(names) ==> texts_of(names@) == given_names(of)
    &&& exists|known: Knows| #[trigger]
        flows(plan.formal(), plans, hunting, known, given_by(of, ordered)) && (ordered ==> orders(
            order,
            plans,
            hunting,
            known,
        ))
}

// ---- What a query's columns are read of
/// The column that a table of which `of` is known holds under a name: an event's `timestamp` is
/// its time.
pub open spec fn read_at(of: Knows, name: Text) -> Text {
    if name == "timestamp"@ && !of.fresh && !of.defined.contains("timestamp"@) {
        "$time"@
    } else {
        name
    }
}

/// Whether a term is, on every row, what a command takes of a column to another table.
pub open spec fn reads_taken(of: Hunting, term: Term, counted: bool, col: Text) -> bool {
    forall|w: World, here: Scope| #[trigger]
        worth(w, term, here, taken_read(hunted(ground(w), of), counted, here.row, col))
}

/// What the term of the `i`th column of a query is worth.
pub open spec fn column_read(of: Hunting, query: Branch, k: Knows, term: Term, i: int) -> bool {
    reads_taken(of, term, query.columns@[i].counted, read_at(k, query.columns@[i].from@))
}

/// The values that the terms of the `map` are worth on a row: the query's columns, then the
/// `$keep`s.
pub open spec fn renamed_values(
    of: Hunting,
    query: Branch,
    all: Seq<(String, Term)>,
    k: Knows,
) -> spec_fn(World, Seq<Value>, Record) -> Seq<Value> {
    |w: World, found: Seq<Value>, row: Record|
        {
            let s = hunted(ground(w), of);
            Seq::new(
                all.len(),
                |j: int|
                    if j < query.columns@.len() {
                        taken_read(
                            s,
                            query.columns@[j].counted,
                            row,
                            read_at(k, query.columns@[j].from@),
                        )
                    } else {
                        key_value(s, k, row, keep_index(k, all[j].0@))
                    },
            )
        }
}

/// What the `map` makes of a row.
pub open spec fn renamed_made(
    of: Hunting,
    query: Branch,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
) -> spec_fn(World, Seq<Value>, Record) -> Record {
    |w: World, found: Seq<Value>, row: Record|
        made_of(
            names_set(all),
            Some(texts_of(keeps)),
            row,
            renamed_values(of, query, all, k)(w, found, row),
        )
}

// ---- A name that is given twice
/// A record that has a name last at a place holds under it what is there.
proof fn lemma_last_place(r: Record, name: Text, i: int)
    requires
        0 <= i < r.len(),
        r[i].0 == name,
        forall|j: int| i < j < r.len() ==> (#[trigger] r[j]).0 != name,
    ensures
        holds(r, name),
        value_at(r, name) == r[i].1,
    decreases r.len(),
{
    lemma_last_index(r, name, i);
}

proof fn lemma_last_index(r: Record, name: Text, i: int)
    requires
        0 <= i < r.len(),
        r[i].0 == name,
        forall|j: int| i < j < r.len() ==> (#[trigger] r[j]).0 != name,
    ensures
        place(r, name) == i,
    decreases r.len(),
{
    if r.last().0 != name {
        assert(i < r.len() - 1);
        let rest = r.drop_last();
        assert forall|j: int| i < j < rest.len() implies (#[trigger] rest[j]).0 != name by {
            assert(rest[j] == r[j]);
        }
        lemma_last_index(rest, name, i);
    } else if i < r.len() - 1 {
        assert(r[r.len() - 1].0 != name);
    }
}

/// A name that a query gives has a column that is the last to say it.
proof fn lemma_gives_some(of: Branch, name: Text, j: int)
    requires
        0 <= j < of.columns@.len(),
        of.columns@[j].name@ == name,
    ensures
        exists|i: int| #[trigger] gives_at(of, name, i),
    decreases of.columns@.len() - j,
{
    if exists|l: int| j < l < of.columns@.len() && (#[trigger] of.columns@[l]).name@ == name {
        let l = choose|l: int|
            j < l < of.columns@.len() && (#[trigger] of.columns@[l]).name@ == name;
        lemma_gives_some(of, name, l);
    } else {
        assert(gives_at(of, name, j));
    }
}

// ---- One row
/// A row that the `map` makes is what the query gives of the row it is made of.
#[verifier::spinoff_prover]
proof fn lemma_renamed_row(
    s: Hunted,
    of: Branch,
    sub: Flow,
    r: int,
    row: Record,
    listed: Seq<Text>,
    keeps: Seq<String>,
    values: Seq<Value>,
    k: Knows,
)
    requires
        sub.rows[r].cols == row,
        sub.clock == (!k.fresh && !k.defined.contains("timestamp"@)),
        listed.len() == values.len(),
        of.columns@.len() <= listed.len(),
        forall|j: int| 0 <= j < of.columns@.len() ==> #[trigger] listed[j] == of.columns@[j].name@,
        forall|j: int|
            0 <= j < of.columns@.len() ==> #[trigger] values[j] == taken_read(
                s,
                of.columns@[j].counted,
                row,
                read_at(k, of.columns@[j].from@),
            ),
        forall|j: int, i: int|
            of.columns@.len() <= j < listed.len() && 0 <= i < of.columns@.len()
                ==> #[trigger] listed[j] != #[trigger] listed[i],
        forall|j: int| of.columns@.len() <= j < listed.len() ==> !seen(#[trigger] listed[j]),
        forall|name: Text| #[trigger] texts_of(keeps).contains(name) ==> !seen(name),
    ensures
        ({
            let new = made_of(listed, Some(texts_of(keeps)), row, values);
            &&& gives_row(s, of, sub, r, new)
            &&& forall|j: int|
                0 <= j < of.columns@.len() ==> holds(new, #[trigger] given_names(of)[j])
        }),
{
    let n = of.columns@.len() as int;
    let keep = Some(texts_of(keeps));
    let new = made_of(listed, keep, row, values);
    let set = set_record(listed, values);
    let left = staying(row, kept_only(keep), none());
    assert forall|name: Text| seen(name) implies #[trigger] value_at(new, name) == given_value(
        s,
        of,
        sub,
        r,
        name,
    ) by {
        if exists|i: int| #[trigger] gives_at(of, name, i) {
            let i = choose|i: int| #[trigger] gives_at(of, name, i);
            assert(listed[i] == name);
            assert forall|j: int| i < j < set.len() implies (#[trigger] set[j]).0 != name by {
                assert(set[j].0 == listed[j]);
                if j < n {
                    assert(listed[j] == of.columns@[j].name@);
                } else {
                    assert(!seen(listed[j]));
                }
            }
            lemma_last_place(set, name, i);
            lemma_over(left, set, name);
            assert(values[i] == taken_read(
                s,
                of.columns@[i].counted,
                row,
                read_at(k, of.columns@[i].from@),
            ));
            assert(read_at(k, of.columns@[i].from@) == place_of(sub, of.columns@[i].from@));
        } else {
            assert(!listed.contains(name)) by {
                if listed.contains(name) {
                    let j = choose|j: int| 0 <= j < listed.len() && listed[j] == name;
                    if j < n {
                        assert(listed[j] == of.columns@[j].name@);
                        lemma_gives_some(of, name, j);
                    } else {
                        assert(!seen(listed[j]));
                    }
                }
            }
            lemma_made_unset(listed, keep, row, values, name);
        }
    }
    assert forall|j: int| 0 <= j < n implies holds(new, #[trigger] given_names(of)[j]) by {
        let name = given_names(of)[j];
        assert(listed[j] == name);
        assert(set[j].0 == name);
        lemma_listed(set, name);
        lemma_over(left, set, name);
    }
}

/// The `map` of a query's columns gives what the query may give, beside what is known of `after`.
#[verifier::spinoff_prover]
pub proof fn lemma_renamed(
    to: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    query: Branch,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    k: Knows,
    after: Knows,
    ordered: bool,
    stood: bool,
)
    requires
        dressed(to, bare),
        is_node(
            bare,
            "map"@,
            seq![("input"@, from), ("set"@, each_pair(all)), ("keep"@, each(keeps))],
        ),
        flows(from, names, of, k, from_query(query.hunt, false)),
        neat(k),
        query.columns@.len() <= all.len(),
        forall|j: int|
            0 <= j < query.columns@.len() ==> (#[trigger] all[j]).0@ == query.columns@[j].name@
                && column_read(of, query, k, all[j].1, j),
        ordered ==> all_plain(given_names(query)) && super::order_told::carried_into(
            names,
            of,
            k,
            all.skip(query.columns@.len() as int),
            keeps,
        ),
        !ordered ==> all.len() == query.columns@.len() && keeps.len() == 0,
        stood ==> after.keys == Ordering::By(carried(k.keys)) && after.sorted == k.sorted && (
        ordered || key_count(k) == 0),
    ensures
        flows(to, names, of, after, given_by(query, stood)),
{
    let n = query.columns@.len() as int;
    let mine = all.take(n);
    let values = renamed_values(of, query, all, k);
    let made = renamed_made(of, query, all, keeps, k);
    let listed = names_set(all);
    assert(all.take(mine.len() as int) =~= mine);
    assert(ordered ==> carried_into(names, of, k, mine, all, keeps));
    assert(terms_worth(names, Seq::empty(), all, values)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, j: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, Seq::empty(), found) && 0
                <= j < all.len() implies #[trigger] worth(
            w,
            all[j].1,
            here,
            values(w, found, here.row)[j],
        ) by {
            let s = hunted(ground(w), of);
            if j < n {
                assert(column_read(of, query, k, all[j].1, j));
                assert(worth(
                    w,
                    all[j].1,
                    here,
                    taken_read(
                        s,
                        query.columns@[j].counted,
                        here.row,
                        read_at(k, query.columns@[j].from@),
                    ),
                ));
            } else {
                let i = lemma_carried_theirs(names, of, k, mine, all, keeps, j);
                lemma_nth("$keep"@, i as nat);
                let other = keep_index(k, all[j].0@);
                assert(nth_name("$keep"@, other as nat) == nth_name("$keep"@, i as nat));
                assert(other == i);
                assert(worth(w, all[j].1, here, rank_of(s, k, here.row)[i]));
            }
        }
    }
    lemma_rows_map(bare, from, names, Seq::empty(), all, Some(keeps), values, made);
    let does = mapped_by(made);
    lemma_placed(to, bare, from, names, Seq::empty(), does);
    let any = |s: Hunted, found: Seq<Value>| true;
    let may = from_query(query.hunt, false);
    let more = given_by(query, stood);
    assert forall|w: World| #[trigger] carries(w, names) implies exists|found: Seq<Value>|
     #[trigger]
        found_at(w, Seq::empty(), found) && any(hunted(ground(w), of), found) by {
        assert(found_at(w, Seq::empty(), Seq::empty()));
        assert(any(hunted(ground(w), of), Seq::empty()));
    }
    assert forall|w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        carries(w, names) && any(hunted(ground(w), of), found) && may(
            hunted(ground(w), of),
            flow_of(hunted(ground(w), of), k, rows),
        ) && #[trigger] does(w, found, rows, out) implies more(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), after, out),
    ) by {
        let s = hunted(ground(w), of);
        let sub = flow_of(s, k, rows);
        let f = flow_of(s, after, out);
        assert(pipeline(s, query.hunt, false, sub));
        assert forall|r: int| 0 <= r < f.rows.len() implies {
            &&& gives_row(s, query, sub, r, (#[trigger] f.rows[r]).cols)
            &&& forall|j: int|
                0 <= j < n ==> holds(f.rows[r].cols, #[trigger] given_names(query)[j])
            &&& stood ==> f.rows[r].rank == sub.rows[r].rank
        } by {
            let row = rows[r].row;
            let v = values(w, found, row);
            assert(f.rows[r].cols == made(w, found, row));
            assert forall|j: int| 0 <= j < n implies #[trigger] listed[j]
                == query.columns@[j].name@ by {
                assert(listed[j] == all[j].0@);
            }
            assert forall|j: int| n <= j < listed.len() implies is_copy(
                k,
                #[trigger] listed[j],
            ) by {
                let i = lemma_carried_theirs(names, of, k, mine, all, keeps, j);
                assert(listed[j] == all[j].0@);
                assert(key_copied(k, i));
            }
            assert forall|j: int| n <= j < listed.len() implies is_ours(#[trigger] listed[j]) by {
                assert(is_copy(k, listed[j]));
                let i = choose|i: int|
                    0 <= i < key_count(k) && #[trigger] key_copied(k, i) && listed[j] == nth_name(
                        "$keep"@,
                        i as nat,
                    );
                lemma_nth_key(i as nat);
            }
            assert forall|j: int, i: int|
                n <= j < listed.len() && 0 <= i < n implies #[trigger] listed[j]
                != #[trigger] listed[i] by {
                assert(is_ours(listed[j]));
                assert(listed[i] == query.columns@[i].name@);
                assert(given_names(query)[i] == listed[i]);
                assert(is_plain(given_names(query)[i]));
            }
            assert forall|j: int| n <= j < listed.len() implies !seen(#[trigger] listed[j]) by {
                assert(is_ours(listed[j]));
            }
            assert forall|name: Text| #[trigger] texts_of(keeps).contains(name) implies !seen(
                name,
            ) by {
                if ordered {
                    let l = choose|l: int| 0 <= l < keeps.len() && texts_of(keeps)[l] == name;
                    assert(keeps_key(k, keeps[l]));
                }
            }
            lemma_renamed_row(s, query, sub, r, row, listed, keeps, v, k);
            if stood {
                if ordered {
                    assert forall|i: int|
                        0 <= i < key_count(k) && #[trigger] key_copied(k, i) implies value_at(
                        made(w, found, row),
                        nth_name("$keep"@, i as nat),
                    ) == key_value(s, k, row, i) by {
                        let at = lemma_carried_copy(names, of, k, mine, all, keeps, i);
                        assert(listed[at] == all[at].0@);
                        lemma_nth("$keep"@, i as nat);
                        let other = keep_index(k, nth_name("$keep"@, i as nat));
                        assert(nth_name("$keep"@, other as nat) == nth_name("$keep"@, i as nat));
                        assert(other == i);
                        assert forall|j: int|
                            0 <= j < listed.len() && n <= j implies #[trigger] v[j] == key_value(
                            s,
                            k,
                            row,
                            keep_index(k, listed[j]),
                        ) by {
                            assert(listed[j] == all[j].0@);
                        }
                        assert forall|j: int| 0 <= j < n implies is_plain(#[trigger] listed[j]) by {
                            assert(given_names(query)[j] == listed[j]);
                        }
                        lemma_renamed_keep(s, k, listed, Some(texts_of(keeps)), row, v, n, at, i);
                    }
                    assert forall|name: Text| #[trigger]
                        texts_of(keeps).contains(name) <==> exists|i: int|
                            0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i)
                                == name by {
                        lemma_carried_text(names, of, k, mine, all, keeps, name);
                    }
                    assert forall|j: int| 0 <= j < n && j < listed.len() implies is_plain(
                        #[trigger] listed[j],
                    ) by {
                        assert(given_names(query)[j] == listed[j]);
                    }
                    lemma_renamed_rank(s, k, after, listed, keeps, row, v, n);
                } else {
                    assert(rank_of(s, after, made(w, found, row)) =~= rank_of(s, k, row));
                }
            }
        }
        assert(f.rows.len() == sub.rows.len());
        assert(gives_rows(s, query, sub, f));
        if stood {
            assert(ways_of(s, after) =~= ways_of(s, k));
            assert(stands_as(sub, f));
        }
    }
    lemma_made(to, from, names, of, Seq::empty(), does, k, after, may, more, any);
}

// ---- The rows of each query
/// Which table and which of its rows each row of all of them is, one table after the other.
pub open spec fn places(of: Seq<Tuples>) -> Seq<(int, int)>
    decreases of.len(),
{
    if of.len() == 0 {
        Seq::empty()
    } else {
        places(of.drop_last()) + Seq::new(of.last().len(), |r: int| (of.len() - 1, r))
    }
}

/// [`places`] says of each row of the flattened tables where it is from, no two of one place, and
/// every row of every table.
proof fn lemma_places(of: Seq<Tuples>)
    ensures
        places(of).len() == of.flatten().len(),
        forall|k: int|
            0 <= k < places(of).len() ==> {
                let (q, r) = #[trigger] places(of)[k];
                &&& 0 <= q < of.len()
                &&& 0 <= r < of[q].len()
                &&& of.flatten()[k] == of[q][r]
            },
        forall|k: int, l: int|
            0 <= k < l < places(of).len() ==> #[trigger] places(of)[k] != #[trigger] places(of)[l],
        forall|q: int, r: int|
            0 <= q < of.len() && 0 <= r < of[q].len() ==> #[trigger] places(of).contains((q, r)),
    decreases of.len(),
{
    if of.len() == 0 {
        assert(of.flatten() =~= Seq::empty());
    } else {
        let rest = of.drop_last();
        let n = of.len() - 1;
        lemma_places(rest);
        rest.lemma_flatten_push(of.last());
        assert(rest.push(of.last()) =~= of);
        let (before, all) = (places(rest), places(of));
        assert forall|k: int| 0 <= k < all.len() implies {
            let (q, r) = #[trigger] all[k];
            &&& 0 <= q < of.len()
            &&& 0 <= r < of[q].len()
            &&& of.flatten()[k] == of[q][r]
        } by {
            if k < before.len() {
                assert(all[k] == before[k]);
                let (q, r) = before[k];
                assert(rest[q] == of[q]);
            }
        }
        assert forall|k: int, l: int| 0 <= k < l < all.len() implies #[trigger] all[k]
            != #[trigger] all[l] by {
            if l < before.len() {
                assert(all[k] == before[k] && all[l] == before[l]);
            } else if k < before.len() {
                assert(all[k] == before[k]);
            }
        }
        assert forall|q: int, r: int|
            0 <= q < of.len() && 0 <= r < of[q].len() implies #[trigger] all.contains((q, r)) by {
            if q < n {
                assert(rest[q] == of[q]);
                assert(before.contains((q, r)));
                let k = choose|k: int| 0 <= k < before.len() && before[k] == (q, r);
                assert(all[k] == (q, r));
            } else {
                assert(all[before.len() + r] == (q, r));
            }
        }
    }
}

/// A `union` of the plans of its queries gives what the meaning says.
#[verifier::spinoff_prover]
pub proof fn lemma_union(
    to: formal::Json,
    bare: formal::Json,
    plans: Seq<Plan>,
    names: Names,
    of: Hunting,
    queries: Seq<Branch>,
    from: Start,
)
    requires
        dressed(to, bare),
        is_node(bare, "union"@, seq![("inputs"@, each(plans))]),
        plans.len() == queries.len() > 0,
        forall|k: int|
            0 <= k < plans.len() ==> flows(
                (#[trigger] plans[k]).formal(),
                names,
                of,
                new_table(true),
                given_by(queries[k], false),
            ),
        from matches Start::Union(_, q) && q@ == queries,
    ensures
        flows(to, names, of, new_table(true), from_start(from)),
{
    let known = new_table(true);
    assert forall|w: World, p: means::Plan, at: Scope|
        carries(w, names) && plain(at) && #[trigger] says_plan(to, p) implies (
    #[trigger] gives_table(w, p, at) matches Ok(rows) && from_start(from)(
        hunted(ground(w), of),
        flow_of(hunted(ground(w), of), known, rows),
    )) by {
        let s = hunted(ground(w), of);
        lemma_dressed_plan(to, bare, p);
        let members = seq![("inputs"@, each(plans))];
        reveal_strlit("node");
        reveal_strlit("inputs");
        reveal_strlit("tag");
        assert("inputs"@.len() == 6 && "node"@.len() == 4 && "tag"@.len() == 3);
        lemma_node(bare, "union"@, members);
        assert(members[0].0 == "inputs"@);
        assert(get(bare, "inputs"@) == Some(each(plans)));
        assert(get(bare, "tag"@) is None);
        lemma_union_says(bare, p);
        let inputs = p->Union_inputs;
        assert(plans_say(each(plans), inputs));
        let n = plans.len();
        let tables = Seq::new(n, |k: int| gives_table(w, inputs[k], input_at(at, k as nat))->Ok_0);
        assert forall|k: int| 0 <= k < n implies {
            &&& #[trigger] gives_table(w, inputs[k], input_at(at, k as nat)) == Ok::<Tuples, Stop>(
                tables[k],
            )
            &&& given_by(queries[k], false)(s, flow_of(s, known, tables[k]))
        } by {
            assert(each(plans)->List_0[k] == plans[k].formal());
            assert(says_plan(plans[k].formal(), inputs[k]));
            assert(plain(input_at(at, k as nat)));
            lemma_flows_at(
                w,
                inputs[k],
                input_at(at, k as nat),
                plans[k].formal(),
                names,
                of,
                known,
                given_by(queries[k], false),
            );
        }
        lemma_union_rows(w, p, at, tables);
        let all = tables.flatten();
        let after = flow_of(s, known, all);
        let which = places(tables);
        lemma_places(tables);
        let subs = Seq::new(
            n,
            |q: int|
                choose|sub: Flow| #[trigger]
                    pipeline(s, queries[q].hunt, false, sub) && gives_rows(
                        s,
                        queries[q],
                        sub,
                        flow_of(s, known, tables[q]),
                    ),
        );
        assert forall|q: int| 0 <= q < n implies pipeline(
            s,
            queries[q].hunt,
            false,
            #[trigger] subs[q],
        ) && gives_rows(s, queries[q], subs[q], flow_of(s, known, tables[q])) by {
            assert(gives_table(w, inputs[q], input_at(at, q as nat)) is Ok);
            let f = flow_of(s, known, tables[q]);
            assert(given_by(queries[q], false)(s, f));
        }
        assert(union_of(s, queries, subs, after, which)) by {
            assert forall|k: int| 0 <= k < which.len() implies is_row(
                subs,
                (#[trigger] which[k]).0,
                which[k].1,
            ) && gives_row(
                s,
                queries[which[k].0],
                subs[which[k].0],
                which[k].1,
                after.rows[k].cols,
            ) by {
                let (q, r) = which[k];
                let f = flow_of(s, known, tables[q]);
                assert(gives_rows(s, queries[q], subs[q], f));
                assert(f.rows[r].cols == after.rows[k].cols);
            }
            assert forall|q: int, r: int| #[trigger] is_row(subs, q, r) implies which.contains(
                (q, r),
            ) by {
                assert(gives_rows(s, queries[q], subs[q], flow_of(s, known, tables[q])));
            }
        }
        assert(is_new(after));
        assert(united(s, queries, subs, after));
        assert(all_given(s, queries, subs));
        assert(some_tables(subs));
    }
    reveal(flows);
}

// ---- The keys that `carried` adds
// As for `columns`.
/// A `$keep{i}` that is set has what the row stands by at `i`.
proof fn lemma_renamed_keep(
    s: Hunted,
    k: Knows,
    listed: Seq<Text>,
    keep: Option<Seq<Text>>,
    row: Record,
    values: Seq<Value>,
    n: int,
    at: int,
    i: int,
)
    requires
        0 <= n <= at < listed.len(),
        listed.len() == values.len(),
        0 <= i,
        listed[at] == nth_name("$keep"@, i as nat),
        forall|j: int| 0 <= j < n ==> is_plain(#[trigger] listed[j]),
        forall|j: int|
            0 <= j < listed.len() && n <= j ==> #[trigger] values[j] == key_value(
                s,
                k,
                row,
                keep_index(k, listed[j]),
            ),
        keep_index(k, nth_name("$keep"@, i as nat)) == i,
    ensures
        value_at(made_of(listed, keep, row, values), nth_name("$keep"@, i as nat)) == key_value(
            s,
            k,
            row,
            i,
        ),
{
    let name = nth_name("$keep"@, i as nat);
    lemma_nth_key(i as nat);
    assert forall|j: int| 0 <= j < listed.len() && #[trigger] listed[j] == name implies values[j]
        == key_value(s, k, row, i) by {
        if j < n {
            assert(is_plain(listed[j]));
        } else {
            assert(values[j] == key_value(s, k, row, keep_index(k, listed[j])));
        }
    }
    lemma_made_set(listed, keep, row, values, name, key_value(s, k, row, i));
}

/// What a row stands by is settled: a list of one value is that value.
proof fn lemma_renamed_settled(s: Hunted, k: Knows, row: Record, i: int)
    requires
        0 <= i < key_count(k),
    ensures
        one(key_value(s, k, row, i)) == key_value(s, k, row, i),
{
    match k.keys {
        Ordering::By(keys) => {
            lemma_one_is_settled(cell(row, keys[i].0));
        },
        Ordering::Grouped(keys) => {
            lemma_rank_settled(s, keys[i].1, cell(row, keys[i].0));
        },
    }
}

/// The row that `columns` makes stands by what the row it is made of did.
#[verifier::spinoff_prover]
proof fn lemma_renamed_rank(
    s: Hunted,
    k: Knows,
    after: Knows,
    listed: Seq<Text>,
    keeps: Seq<String>,
    row: Record,
    values: Seq<Value>,
    n: int,
)
    requires
        neat(k),
        after.keys == Ordering::By(carried(k.keys)),
        listed.len() == values.len(),
        forall|j: int| 0 <= j < n && j < listed.len() ==> is_plain(#[trigger] listed[j]),
        forall|j: int| n <= j < listed.len() ==> is_copy(k, #[trigger] listed[j]),
        forall|i: int|
            0 <= i < key_count(k) && #[trigger] key_copied(k, i) ==> value_at(
                made_of(listed, Some(texts_of(keeps)), row, values),
                nth_name("$keep"@, i as nat),
            ) == key_value(s, k, row, i),
        forall|name: Text| #[trigger]
            texts_of(keeps).contains(name) <==> exists|i: int|
                0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name,
    ensures
        rank_of(s, after, made_of(listed, Some(texts_of(keeps)), row, values)) == rank_of(
            s,
            k,
            row,
        ),
{
    let keep = Some(texts_of(keeps));
    let new = made_of(listed, keep, row, values);
    assert(rank_of(s, after, new).len() == key_count(k));
    assert(rank_of(s, k, row).len() == key_count(k));
    assert forall|i: int| 0 <= i < key_count(k) implies #[trigger] rank_of(s, after, new)[i]
        == rank_of(s, k, row)[i] by {
        if key_copied(k, i) {
            lemma_nth_key(i as nat);
            lemma_dotless(new, nth_name("$keep"@, i as nat));
            lemma_renamed_settled(s, k, row, i);
        } else {
            lemma_renamed_own_key(s, k, listed, keeps, row, values, n, i);
        }
    }
    assert(rank_of(s, after, new) =~= rank_of(s, k, row));
}

/// A key of the lowering's own stays where it is.
#[verifier::spinoff_prover]
proof fn lemma_renamed_own_key(
    s: Hunted,
    k: Knows,
    listed: Seq<Text>,
    keeps: Seq<String>,
    row: Record,
    values: Seq<Value>,
    n: int,
    i: int,
)
    requires
        neat(k),
        0 <= i < key_count(k),
        !key_copied(k, i),
        listed.len() == values.len(),
        forall|j: int| 0 <= j < n && j < listed.len() ==> is_plain(#[trigger] listed[j]),
        forall|j: int| n <= j < listed.len() ==> is_copy(k, #[trigger] listed[j]),
        texts_of(keeps).contains(key_name(k, i)),
    ensures
        ({
            let new = made_of(listed, Some(texts_of(keeps)), row, values);
            cell(new, key_name(k, i)) == cell(row, key_name(k, i))
        }),
{
    let new = made_of(listed, Some(texts_of(keeps)), row, values);
    let name = key_name(k, i);
    let keys = k.keys->By_0;
    assert(neat_key(keys[i].0, i));
    assert(neat_key(name, i) && is_ours(name));
    assert(!listed.contains(name)) by {
        if listed.contains(name) {
            let j = choose|j: int| 0 <= j < listed.len() && listed[j] == name;
            if j < n {
                assert(is_plain(listed[j]));
            } else {
                assert(is_copy(k, listed[j]));
                let other = choose|o: int|
                    0 <= o < key_count(k) && #[trigger] key_copied(k, o) && listed[j] == nth_name(
                        "$keep"@,
                        o as nat,
                    );
                reveal_strlit("$keep");
                lemma_nth("$keep"@, other as nat);
                assert(name.take("$keep"@.len() as int) =~= "$keep"@);
                assert(starts(name, "$keep"@));
                assert(other == i);
            }
        }
    }
    lemma_made_unset(listed, Some(texts_of(keeps)), row, values, name);
    lemma_dotless(new, name);
    lemma_dotless(row, name);
}

/// The columns of the query's are set first.
proof fn lemma_carried_mine(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    j: int,
)
    requires
        carried_into(names, of, k, mine, all, keeps),
        0 <= j < mine.len(),
    ensures
        all[j] == mine[j],
{
    assert(all.take(mine.len() as int)[j] == mine[j]);
}

/// What comes after them is the `$keep` of a key that is copied.
proof fn lemma_carried_theirs(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    j: int,
) -> (i: int)
    requires
        carried_into(names, of, k, mine, all, keeps),
        mine.len() <= j < all.len(),
    ensures
        0 <= i < key_count(k),
        key_copied(k, i),
        all[j].0@ == nth_name("$keep"@, i as nat),
        holds_key(names, of, k, all[j].1, i),
{
    let more = all.skip(mine.len() as int);
    assert(more[j - mine.len()] == all[j]);
    assert(copies_key(names, of, k, more[j - mine.len()]));
    choose|i: int|
        0 <= i < carried(k.keys).len() && all[j].0@ == nth_name("$keep"@, i as nat) && (
        #[trigger] carried(k.keys)[i]).0 == all[j].0@ && !stays(k, i) && holds_key(
            names,
            of,
            k,
            all[j].1,
            i,
        )
}

/// Each key that is copied has its `$keep`.
proof fn lemma_carried_copy(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    i: int,
) -> (j: int)
    requires
        carried_into(names, of, k, mine, all, keeps),
        0 <= i < key_count(k),
        key_copied(k, i),
    ensures
        mine.len() <= j < all.len(),
        all[j].0@ == nth_name("$keep"@, i as nat),
{
    let more = all.skip(mine.len() as int);
    assert(carried(k.keys).len() == key_count(k));
    assert(!stays(k, i));
    assert(key_seen(names, of, k, more, keeps, i));
    assert(carried(k.keys)[i].0 == nth_name("$keep"@, i as nat));
    let at = choose|at: int|
        0 <= at < more.len() && (#[trigger] more[at]).0@ == carried(k.keys)[i].0 && holds_key(
            names,
            of,
            k,
            more[at].1,
            i,
        );
    assert(more[at] == all[at + mine.len()]);
    at + mine.len()
}

/// The names that are kept are those of the keys that are not copied.
proof fn lemma_carried_text(
    names: Names,
    of: Hunting,
    k: Knows,
    mine: Seq<(String, Term)>,
    all: Seq<(String, Term)>,
    keeps: Seq<String>,
    name: Text,
)
    requires
        carried_into(names, of, k, mine, all, keeps),
    ensures
        texts_of(keeps).contains(name) <==> exists|i: int|
            0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name,
{
    let more = all.skip(mine.len() as int);
    assert(carried(k.keys).len() == key_count(k));
    if texts_of(keeps).contains(name) {
        let j = choose|j: int| 0 <= j < keeps.len() && texts_of(keeps)[j] == name;
        assert(keeps_key(k, keeps[j]));
        let i = choose|i: int|
            0 <= i < carried(k.keys).len() && name == (#[trigger] carried(k.keys)[i]).0 && stays(
                k,
                i,
            );
        assert(!key_copied(k, i));
        assert(key_name(k, i) == name);
    }
    if exists|i: int|
        0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name {
        let i = choose|i: int|
            0 <= i < key_count(k) && !#[trigger] key_copied(k, i) && key_name(k, i) == name;
        assert(stays(k, i));
        assert(key_seen(names, of, k, more, keeps, i));
        let j = choose|j: int|
            0 <= j < keeps.len() && (#[trigger] keeps[j])@ == carried(k.keys)[i].0;
        assert(texts_of(keeps)[j] == name);
    }
}

} // verus!
