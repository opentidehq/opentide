//! What the plan that `lookup` makes does to a row.
//!
//! The chain is a `map` that empties the hidden columns `$lookup{i}`, an `apply` whose plan is
//! a `reference`, a `filter`, a `keep` of one row and a `project` of the columns taken under
//! the hidden names, and a `map` that gives them their names. [`lemma_lookup`] says that the
//! chain makes of the table what the command does; [`lemma_inner`] what the plan of the
//! `apply` gives for one row of the query.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::{Does, How, Key, Lookup, Stage};
use opentide_semantics::address::read_network;
use opentide_semantics::canonical::get;
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{Scope, Stop, Table as Tuples, Tuple, as_map, is_order};
use opentide_semantics::equation::{filter_is, keep_is, map_is, reference_is};
use opentide_semantics::json as formal;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::{World, table as gives_table};
use opentide_semantics::merged_near::lemma_merged;
use opentide_semantics::module as means;
use opentide_semantics::nodes::{merged, stored, unbacked};
use opentide_semantics::reading::each_row_same;
use opentide_semantics::test::in_network;
use opentide_semantics::value::{
    Record, Text, Value, holds, lemma_one_is_settled, one, over, value_at,
};
use opentide_semantics::words::{Dir, Place};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::meaning::{case_of, value};
use super::flows::{
    Hunting, Knows, Ordering, after_knows, beside, carries, commands, flow_of, found_at, hunted,
    is_ours, is_plain, keeps_order, lemma_made_less, lemma_placed, lemma_then,
    lemma_widened_beside, makes, mapped, mapped_by, neat, neat_key, nth_name, plain, puts_beside,
    rank_of, starts, ways_of, widens, windows_read,
};
use super::lookup_read_told::lemma_dressed_worth;
use super::lookup_told::{code_key, code_length, is_range, lemma_code_key};
use super::meaning::combine::{
    enriched, key_matches, last_range, looked_up, prefix_length, row_matches, taken_from,
    taken_row, takes_at, whole_prefix,
};
use super::meaning::{Flow, Hunted, cell, is_box, on, seen};
use super::order_told::{lemma_count_set, reads_column};
use super::rows_told::{
    lemma_made_set, lemma_made_unset, lemma_nth, lemma_rows_map, lemma_same_cell, made_of,
    map_members, names_set, terms_worth, texts_of,
};
use crate::form::{Constant, From, Order, Predicate, Term, Value as _};
use crate::made::nodes::{
    is_node, lemma_apply_says, lemma_keep_says, lemma_map_says, lemma_order, lemma_order_key,
    lemma_reference_says, says_order,
};
use crate::made::{
    Reads as _, constant_says, dressed, each, each_pair, each_says, lemma_dressed,
    lemma_dressed_plan, pair, says, says_plan, says_term,
};
use crate::told::applied::{lemma_with_map, passed_in};
use crate::told::joined::{laid, lemma_apply_runs, lemma_each_gives, run_gives, run_place};
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::rows::{
    directions, is_sorted, lemma_filter_on, lemma_keep_sorted_on, lemma_map_on, set_on, stands,
    within,
};
use crate::told::{
    first_in, gives, lemma_all_tells, lemma_constant_worth, tells, true_when, worth,
};

verus! {

// ---- The names of the chain
/// The hidden column of the taken column at `i`.
pub open spec fn hidden(i: int) -> Text {
    nth_name("$lookup"@, i as nat)
}

/// The parameter of the key at `i`.
pub open spec fn param(i: int) -> Text {
    nth_name("k"@, i as nat)
}

// ---- What each node is to do to a row
/// What the keys of a row of the query are worth.
pub open spec fn key_values(s: Hunted, by: Seq<Key>, found: Seq<Value>, row: Record) -> Seq<Value> {
    Seq::new(by.len(), |k: int| value(on(s, row, found), by[k].value))
}

/// The rows of the table, as the meaning has them.
pub open spec fn table_of(s: Hunted, of: Lookup) -> Seq<Record> {
    (s.env.references)(of.table@).map_values(|row: Record| stored(row))
}

/// The row that the plan of the `apply` gives of a row of the table.
pub open spec fn hidden_row(of: Lookup, table: Record) -> Record {
    made_of(
        Seq::new(of.taken@.len(), |i: int| hidden(i)),
        None,
        Seq::empty(),
        Seq::new(of.taken@.len(), |i: int| one(cell(table, of.taken@[i].0@))),
    )
}

/// The columns that the `project` of the inner plan sets.
pub open spec fn hidden_record(of: Lookup, table: Record) -> Record {
    Seq::new(of.taken@.len(), |i: int| (hidden(i), one(cell(table, of.taken@[i].0@))))
}

/// A row after the `apply`: with the columns of the row that it takes, or as it was.
pub open spec fn joined_row(
    s: Hunted,
    of: Lookup,
    found: Seq<Value>,
    before: Record,
    after: Record,
) -> bool {
    let table = table_of(s, of);
    ||| after == before && forall|j: int|
        0 <= j < table.len() ==> !row_matches(s, of.by@, before, found, #[trigger] table[j])
    ||| exists|j: int| #[trigger]
        taken_row(s, of, before, found, j) && after == merged(before, hidden_row(of, table[j]))
}

/// The `apply` over the rows.
pub open spec fn joins_rows(hunting: Hunting, of: Lookup) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        out.len() == rows.len() && forall|i: int|
            0 <= i < rows.len() ==> joined_row(
                hunted(ground(w), hunting),
                of,
                found,
                rows[i].row,
                #[trigger] out[i].row,
            )
}

/// The `map` that empties the hidden columns.
pub open spec fn clears(taken: int) -> spec_fn(World, Seq<Value>, Record) -> Record {
    |w: World, found: Seq<Value>, row: Record|
        made_of(
            Seq::new(taken as nat, |i: int| hidden(i)),
            None,
            row,
            Seq::new(taken as nat, |i: int| Value::Missing),
        )
}

/// The names that are taken.
pub open spec fn new_names(of: Lookup) -> Seq<Text> {
    of.taken@.map_values(|x: (String, String)| x.1@)
}

/// The `map` that gives the columns their names.
pub open spec fn names_rows(of: Lookup) -> spec_fn(World, Seq<Value>, Record) -> Record {
    |w: World, found: Seq<Value>, row: Record|
        made_of(
            new_names(of),
            None,
            row,
            Seq::new(of.taken@.len(), |i: int| one(cell(row, hidden(i)))),
        )
}

// ---- What the terms of the chain are worth
/// Whether a test is true of the rows of the table that match a key, where the key's value is
/// passed in under `name`.
pub open spec fn key_told(
    names: Names,
    hunting: Hunting,
    key: Key,
    name: Text,
    test: Predicate,
) -> bool {
    forall|w: World, here: Scope, v: Value|
        #![trigger carries(w, names), here.params.contains_pair(name, v)]
        carries(w, names) && plain(here) && here.params.contains_pair(name, v) ==> true_when(
            w,
            test,
            here,
            code_key(
                hunted(ground(w), hunting),
                key.how,
                case_of(on(hunted(ground(w), hunting), here.row, Seq::empty()), false),
                v,
                cell(here.row, key.column@),
            ),
        )
}

/// Whether a predicate is true of the rows of the table that match every key, for the values
/// of a row of the query that are passed in.
pub open spec fn meets_rows(
    names: Names,
    hunting: Hunting,
    by: Seq<Key>,
    meets: Predicate,
) -> bool {
    forall|w: World, here: Scope, row: Record, found: Seq<Value>|
        #![trigger carries(w, names), key_values(hunted(ground(w), hunting), by, found, row),
            true_when(w, meets, here, true)]
        #![trigger carries(w, names), row_matches(hunted(ground(w), hunting), by, row, found,
            here.row)]
        carries(w, names) && plain(here) && (forall|k: int|
            0 <= k < by.len() ==> #[trigger] here.params.contains_pair(
                param(k),
                key_values(hunted(ground(w), hunting), by, found, row)[k],
            )) ==> true_when(
            w,
            meets,
            here,
            row_matches(hunted(ground(w), hunting), by, row, found, here.row),
        )
}

/// An order by the longest prefix of the ranges of a column.
pub open spec fn longest(order: Order, column: Text) -> bool {
    &&& order.0@.len() == 1
    &&& order.0@[0].1.formal() == Dir::Desc.formal()
    &&& order.0@[0].2.formal() == Place::Last.formal()
    &&& forall|w: World, here: Scope|
        is_range(one(cell(here.row, column))) ==> #[trigger] worth(
            w,
            order.0@[0].0,
            here,
            Value::Int(code_length(one(cell(here.row, column)))),
        )
}

/// The number of the last network key among the first `n`, or -1.
pub open spec fn last_network(by: Seq<Key>, n: int) -> int
    decreases n,
{
    if n <= 0 {
        -1
    } else if by[n - 1].how is Cidr {
        n - 1
    } else {
        last_network(by, n - 1)
    }
}

/// The order after the first `n` keys: by the last of the network keys, or none.
pub open spec fn ranged_by(order: Order, by: Seq<Key>, n: int) -> bool {
    if last_network(by, n) < 0 {
        order.0@.len() == 0
    } else {
        longest(order, by[last_network(by, n)].column@)
    }
}

/// Which key that is.
pub proof fn lemma_last_network(by: Seq<Key>, n: int)
    requires
        0 <= n <= by.len(),
    ensures
        -1 <= last_network(by, n) < n,
        last_network(by, n) >= 0 ==> by[last_network(by, n)].how is Cidr,
        forall|m: int| last_network(by, n) < m < n ==> !((#[trigger] by[m]).how is Cidr),
    decreases n,
{
    if n > 0 && !(by[n - 1].how is Cidr) {
        lemma_last_network(by, n - 1);
    }
}

/// What a key's test is proved to say is what is asked of it.
pub proof fn lemma_key_told(test: Predicate, names: Names, hunting: Hunting, key: Key, name: Text)
    requires
        forall|w: World, here: Scope, v: Value|
            #![trigger carries(w, names), here.params.contains_pair(name, v)]
            carries(w, names) && plain(here) && here.params.contains_pair(name, v) ==> true_when(
                w,
                test,
                here,
                code_key(
                    hunted(ground(w), hunting),
                    key.how,
                    case_of(on(hunted(ground(w), hunting), here.row, Seq::empty()), false),
                    v,
                    cell(here.row, key.column@),
                ),
            ),
    ensures
        key_told(names, hunting, key, name, test),
{
}

/// Whether a term is worth no value wherever it is.
pub open spec fn worth_missing(term: Term) -> bool {
    forall|w: World, here: Scope| #[trigger] worth(w, term, here, Value::Missing)
}

/// A null that a query writes somewhere is worth no value.
pub proof fn lemma_null(r: Term, bare: Term)
    requires
        dressed(r.formal(), bare.formal()),
        forall|x: means::Term| #[trigger]
            says_term(bare.formal(), x) ==> (x matches means::Term::Const(v) && constant_says(
                Constant::Missing.says(),
                v,
            )),
    ensures
        worth_missing(r),
{
    assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Missing) by {
        lemma_constant_worth(w, Constant::Missing, bare, here);
        lemma_dressed_worth(w, r, bare, here, Value::Missing);
    }
}

/// The test of the one key is the test of them all.
pub proof fn lemma_meets_one(names: Names, hunting: Hunting, by: Seq<Key>, one: Predicate)
    requires
        by.len() == 1,
        key_told(names, hunting, by[0], param(0), one),
    ensures
        meets_rows(names, hunting, by, one),
{
    assert forall|w: World, here: Scope, row: Record, found: Seq<Value>|
        #![trigger carries(w, names), row_matches(hunted(ground(w), hunting), by, row, found,
            here.row)]
        carries(w, names) && plain(here) && (forall|k: int|
            0 <= k < by.len() ==> #[trigger] here.params.contains_pair(
                param(k),
                key_values(hunted(ground(w), hunting), by, found, row)[k],
            )) implies true_when(
        w,
        one,
        here,
        row_matches(hunted(ground(w), hunting), by, row, found, here.row),
    ) by {
        let s = hunted(ground(w), hunting);
        let v = key_values(s, by, found, row)[0];
        assert(here.params.contains_pair(param(0), v));
        let q = on(s, row, found);
        let held = code_key(
            s,
            by[0].how,
            case_of(on(s, here.row, Seq::empty()), false),
            v,
            cell(here.row, by[0].column@),
        );
        lemma_key_matched(s, by[0], row, found, here.row);
        assert(held == row_matches(s, by, row, found, here.row)) by {
            if held {
                assert forall|i: int| 0 <= i < by.len() implies key_matches(
                    s,
                    (#[trigger] by[i]).how,
                    case_of(q, false),
                    value(q, by[i].value),
                    cell(here.row, by[i].column@),
                ) by {}
            }
        }
        assert(true_when(w, one, here, held));
    }
}

/// What the test of a key says of a row of the table is what the meaning does.
proof fn lemma_key_matched(s: Hunted, key: Key, row: Record, found: Seq<Value>, table: Record)
    ensures
        code_key(
            s,
            key.how,
            case_of(on(s, table, Seq::empty()), false),
            value(on(s, row, found), key.value),
            cell(table, key.column@),
        ) == key_matches(
            s,
            key.how,
            case_of(on(s, row, found), false),
            value(on(s, row, found), key.value),
            cell(table, key.column@),
        ),
{
    assert(case_of(on(s, table, Seq::empty()), false) == case_of(on(s, row, found), false));
    lemma_code_key(
        s,
        key.how,
        case_of(on(s, row, found), false),
        value(on(s, row, found), key.value),
        cell(table, key.column@),
    );
}

/// The tests of the keys together are the test of them all.
pub proof fn lemma_meets_all(
    names: Names,
    hunting: Hunting,
    by: Seq<Key>,
    listed: Seq<Predicate>,
    bare: Predicate,
    r: Predicate,
)
    requires
        listed.len() == by.len(),
        forall|k: int|
            0 <= k < by.len() ==> key_told(names, hunting, by[k], param(k), #[trigger] listed[k]),
        forall|p: means::Predicate| #[trigger]
            says(bare.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                listed,
                ps,
            )),
        dressed(r.formal(), bare.formal()),
    ensures
        meets_rows(names, hunting, by, r),
{
    assert forall|w: World, here: Scope, row: Record, found: Seq<Value>|
        #![trigger carries(w, names), row_matches(hunted(ground(w), hunting), by, row, found,
            here.row)]
        carries(w, names) && plain(here) && (forall|k: int|
            0 <= k < by.len() ==> #[trigger] here.params.contains_pair(
                param(k),
                key_values(hunted(ground(w), hunting), by, found, row)[k],
            )) implies true_when(
        w,
        r,
        here,
        row_matches(hunted(ground(w), hunting), by, row, found, here.row),
    ) by {
        let s = hunted(ground(w), hunting);
        let q = on(s, row, found);
        let hold = Seq::new(
            by.len(),
            |i: int|
                key_matches(
                    s,
                    by[i].how,
                    case_of(q, false),
                    value(q, by[i].value),
                    cell(here.row, by[i].column@),
                ),
        );
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == row_matches(
            s,
            by,
            row,
            found,
            here.row,
        )) by {
            if forall|i: int| 0 <= i < hold.len() ==> hold[i] {
                assert forall|i: int| 0 <= i < by.len() implies key_matches(
                    s,
                    (#[trigger] by[i]).how,
                    case_of(q, false),
                    value(q, by[i].value),
                    cell(here.row, by[i].column@),
                ) by {
                    assert(hold[i]);
                }
            }
            if row_matches(s, by, row, found, here.row) {
                assert forall|i: int| 0 <= i < hold.len() implies hold[i] by {
                    assert(by[i] == by[i]);
                }
            }
        }
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            here,
            row_matches(s, by, row, found, here.row),
        ) by {
            lemma_dressed(r.formal(), bare.formal(), p);
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                here,
                hold[i],
            ) by {
                let v = key_values(s, by, found, row)[i];
                assert(here.params.contains_pair(param(i), v));
                assert(key_told(names, hunting, by[i], param(i), listed[i]));
                lemma_key_matched(s, by[i], row, found, here.row);
                assert(true_when(w, listed[i], here, hold[i]));
                assert(says(listed[i].formal(), ps[i]));
            }
            lemma_all_tells(w, ps, here, hold);
        }
    }
}

/// A column taken under a name that a command can give is plain.
pub proof fn lemma_usable_taken(of: Lookup, j: int)
    requires
        !super::meaning::rows::unusable(new_names(of)),
        0 <= j < of.taken@.len(),
    ensures
        is_plain(of.taken@[j].1@),
{
    assert(new_names(of)[j] == of.taken@[j].1@);
}

// ---- The names are each their own
proof fn lemma_hidden(i: int, j: int)
    requires
        0 <= i,
        0 <= j,
    ensures
        hidden(i) == hidden(j) ==> i == j,
        hidden(i).len() > 0,
        hidden(i)[0] == '$',
        starts(hidden(i), "$lookup"@),
        !seen(hidden(i)),
        !hidden(i).contains('.'),
{
    reveal_strlit("$lookup");
    reveal_strlit("$time");
    lemma_nth("$lookup"@, i as nat);
    lemma_nth("$lookup"@, j as nat);
    let name = hidden(i);
    assert(!"$lookup"@.contains('.'));
    assert(name.take(7) =~= "$lookup"@);
    assert(name[0] == "$lookup"@[0] && name[1] == "$lookup"@[1]);
    assert(name != "$time"@) by {
        assert("$time"@[1] == 't');
    }
}

// ---- What is passed in
/// Each of some values that are set under names of their own is in the map under its name.
proof fn lemma_passed(given: Seq<(Text, Value)>)
    requires
        forall|i: int, j: int|
            0 <= i < j < given.len() ==> (#[trigger] given[i]).0 != (#[trigger] given[j]).0,
    ensures
        forall|i: int|
            0 <= i < given.len() ==> as_map(over(Seq::empty(), given)).contains_pair(
                (#[trigger] given[i]).0,
                given[i].1,
            ),
    decreases given.len(),
{
    if given.len() > 0 {
        let less = given.drop_last();
        lemma_passed(less);
        lemma_with_map(over(Seq::empty(), less), given.last().0, given.last().1);
        assert forall|i: int| 0 <= i < given.len() implies as_map(
            over(Seq::empty(), given),
        ).contains_pair((#[trigger] given[i]).0, given[i].1) by {
            if i < less.len() {
                assert(less[i] == given[i]);
                assert(given[i].0 != given[given.len() - 1].0);
            }
        }
    }
}

// ---- The `keep`
/// The `keep` of the inner plan is read as one of one row, by its order.
#[verifier::spinoff_prover]
proof fn lemma_keep_read(
    j: formal::Json,
    from: formal::Json,
    count: formal::Json,
    order: Order,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, from),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(count) == Some(c) ==> c == means::Choice::Set(1nat),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input, n, per, order: by, ties, past } && {
            &&& says_plan(from, *input)
            &&& per.terms.len() == 0
            &&& n == means::Choice::Set(1nat)
            &&& says_order(order.formal(), by)
            &&& ties == means::Choice::Set(opentide_semantics::words::KeepTies::Pick)
            &&& past == means::Choice::Set(opentide_semantics::words::PastKeep::Cut)
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    reveal_strlit("ties");
    reveal_strlit("past");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    let members = seq![
        ("input"@, from),
        ("n"@, count),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3);
    assert("order"@.len() == 5 && "ties"@.len() == 4 && "past"@.len() == 4);
    assert("missing_key"@.len() == 11 && "list_key"@.len() == 8);
    assert("node"@[0] == 'n' && "ties"@[0] == 't' && "past"@[0] == 'p');
    lemma_node(j, "keep"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "n"@ && members[2].0 == "per"@
        && members[3].0 == "order"@);
    assert(get(j, "input"@) == Some(from));
    assert(get(j, "n"@) == Some(count));
    assert(get(j, "per"@) == Some(each(Seq::<Term>::empty())));
    assert(get(j, "order"@) == Some(order.formal()));
    assert(get(j, "ties"@) is None);
    assert(get(j, "past"@) is None);
    assert(get(j, "missing_key"@) is None);
    assert(get(j, "list_key"@) is None);
    lemma_keep_says(j, p);
    assert(each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
}

/// What the `keep` of the inner plan gives of its rows: none of none, else one of them, which
/// with a network key is one whose prefix none is longer than.
#[verifier::spinoff_prover]
proof fn lemma_one_kept(
    w: World,
    p: means::Plan,
    at: Scope,
    j: formal::Json,
    from: formal::Json,
    count: formal::Json,
    order: Order,
    column: Text,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, from),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(count) == Some(c) ==> c == means::Choice::Set(1nat),
        order.0@.len() == 0 || longest(order, column),
        says_plan(j, p),
        gives_table(w, *p->Keep_input, at.part(0)) matches Ok(rows) && (order.0@.len() > 0
            ==> forall|i: int|
            0 <= i < rows.len() ==> is_range(one(cell((#[trigger] rows[i]).row, column)))),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && (gives_table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) && (gives_table(w, p, at) matches Ok(out) && if rows.len() == 0 {
            out.len() == 0
        } else {
            exists|m: int|
                0 <= m < rows.len() && out == seq![#[trigger] rows[m]] && (order.0@.len() > 0
                    ==> forall|i: int|
                    0 <= i < rows.len() ==> code_length(one(cell((#[trigger] rows[i]).row, column)))
                        <= code_length(one(cell(rows[m].row, column))))
        })),
{
    lemma_keep_read(j, from, count, order, p);
    if let means::Plan::Keep { input, n, per, order: by, ties, past } = p {
        assert(per.terms.len() == 0);
        assert(n == means::Choice::Set(1nat));
        assert(says_order(order.formal(), by));
        lemma_order(order, by);
        let ks = by->Set_0;
        let values = |row: Record|
            if order.0@.len() == 0 {
                Seq::<Value>::empty()
            } else {
                seq![Value::Int(code_length(one(cell(row, column))))]
            };
        let good = |row: Record| order.0@.len() > 0 ==> is_range(one(cell(row, column)));
        assert forall|here: Scope, i: int|
            within(here, at) && good(here.row) && 0 <= i < ks.len() implies #[trigger] gives(
            w,
            ks[i].by,
            here,
            values(here.row)[i],
        ) by {
            lemma_order_key(order.0@[i], ks[i]);
            assert(i == 0);
            assert(worth(
                w,
                order.0@[0].0,
                here,
                Value::Int(code_length(one(cell(here.row, column)))),
            ));
        }
        lemma_keep_sorted_on(w, p, at, values, good);
        let rows = gives_table(w, *input, at.part(0))->Ok_0;
        let out = gives_table(w, p, at)->Ok_0;
        let turn = choose|turn: Seq<int>| #[trigger]
            is_order(turn, rows.len()) && is_sorted(rows, turn, directions(w.env, ks), values)
                && out == first_in(rows, turn, opentide_semantics::env::taken(w.env, n));
        if rows.len() > 0 {
            let m = turn[0];
            assert(0 <= m < rows.len());
            assert(out =~= seq![rows[m]]);
            if order.0@.len() > 0 {
                lemma_order_key(order.0@[0], ks[0]);
                let ways = directions(w.env, ks);
                assert(ks[0].dir == means::Choice::Set(Dir::Desc) && ks[0].missing
                    == means::Choice::Set(Place::Last)) by {
                    crate::made::nodes::lemma_set(Dir::Desc, ks[0].dir);
                    crate::made::nodes::lemma_set(Place::Last, ks[0].missing);
                }
                assert(ways =~= seq![(Dir::Desc, Place::Last)]);
                lemma_first_longest(rows, turn, column, values);
            }
        }
    }
}

/// A power of two is a number above none.
proof fn lemma_unit(n: nat)
    ensures
        opentide_semantics::value::two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_unit((n - 1) as nat);
    }
}

/// The first of rows ordered by their prefixes has one that none is longer than.
proof fn lemma_first_longest(
    rows: Tuples,
    turn: Seq<int>,
    column: Text,
    values: spec_fn(Record) -> Seq<Value>,
)
    requires
        rows.len() > 0,
        is_order(turn, rows.len()),
        is_sorted(rows, turn, seq![(Dir::Desc, Place::Last)], values),
        forall|row: Record| #[trigger]
            values(row) == seq![Value::Int(code_length(one(cell(row, column))))],
    ensures
        forall|i: int|
            0 <= i < rows.len() ==> code_length(one(cell((#[trigger] rows[i]).row, column)))
                <= code_length(one(cell(rows[turn[0]].row, column))),
{
    let ways = seq![(Dir::Desc, Place::Last)];
    assert forall|i: int| 0 <= i < rows.len() implies code_length(
        one(cell((#[trigger] rows[i]).row, column)),
    ) <= code_length(one(cell(rows[turn[0]].row, column))) by {
        crate::told::lemma_is_order(turn, rows.len());
        assert(turn.contains(i));
        let b = choose|b: int| 0 <= b < turn.len() && turn[b] == i;
        if b > 0 {
            let x = as_keys(values(rows[turn[0]].row));
            let y = as_keys(values(rows[turn[b]].row));
            assert(!(stands(ways, x, y, ways.len()) is After));
            let p = code_length(one(cell(rows[turn[0]].row, column)));
            let q = code_length(one(cell(rows[i].row, column)));
            let unit = opentide_semantics::value::two_to(1074) as int;
            assert(x =~= seq![opentide_semantics::value::Key::Number(p * unit)]);
            assert(y =~= seq![opentide_semantics::value::Key::Number(q * unit)]);
            lemma_unit(1074);
            assert(p < q ==> p * unit < q * unit) by (nonlinear_arith)
                requires
                    unit > 0,
            ;
            reveal_with_fuel(stands, 2);
            reveal_with_fuel(opentide_semantics::value::keys, 2);
        }
    }
}

// ---- The plan of the `apply`
/// What the plan of the `apply` gives for one row of the query, whose keys are passed in: the
/// hidden columns of a row of the table that the row takes, or nothing where none matches.
#[verifier::spinoff_prover]
proof fn lemma_inner(
    w: World,
    p: means::Plan,
    here: Scope,
    names: Names,
    hunting: Hunting,
    of: Lookup,
    found: Seq<Value>,
    row: Record,
    columns: Seq<String>,
    meets: Predicate,
    order: Order,
    held: Seq<(String, Term)>,
    empty: Seq<String>,
    count: formal::Json,
    ref_bare: formal::Json,
    ref_j: formal::Json,
    filt_bare: formal::Json,
    filt_j: formal::Json,
    keep_bare: formal::Json,
    keep_j: formal::Json,
    proj_bare: formal::Json,
    proj_j: formal::Json,
)
    requires
        carries(w, names),
        plain(here),
        forall|k: int|
            0 <= k < of.by@.len() ==> #[trigger] here.params.contains_pair(
                param(k),
                key_values(hunted(ground(w), hunting), of.by@, found, row)[k],
            ),
        meets_rows(names, hunting, of.by@, meets),
        ranged_by(order, of.by@, of.by@.len() as int),
        held.len() == of.taken@.len(),
        forall|i: int|
            0 <= i < held.len() ==> (#[trigger] held[i]).0@ == hidden(i) && reads_column(
                held[i].1,
                of.taken@[i].0@,
            ),
        empty.len() == 0,
        forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(count) == Some(c) ==> c == means::Choice::Set(1nat),
        is_node(
            ref_bare,
            "reference"@,
            seq![("name"@, formal::Json::Str(of.table@)), ("columns"@, each(columns))],
        ),
        dressed(ref_j, ref_bare),
        forall|p: means::Plan| #[trigger]
            says_plan(filt_bare, p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(ref_j, *input) && says(meets.formal(), condition)),
        dressed(filt_j, filt_bare),
        is_node(
            keep_bare,
            "keep"@,
            seq![
                ("input"@, filt_j),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        dressed(keep_j, keep_bare),
        is_node(proj_bare, "map"@, map_members(keep_j, held, Some(empty))),
        dressed(proj_j, proj_bare),
        says_plan(proj_j, p),
    ensures
        gives_table(w, p, here) matches Ok(out) && ({
            let s = hunted(ground(w), hunting);
            let table = table_of(s, of);
            if forall|j: int|
                0 <= j < table.len() ==> !row_matches(s, of.by@, row, found, #[trigger] table[j]) {
                out.len() == 0
            } else {
                exists|j: int| #[trigger]
                    taken_row(s, of, row, found, j) && out == seq![
                        Tuple { row: hidden_row(of, table[j]), behind: Set::empty() },
                    ]
            }
        }),
{
    let s = hunted(ground(w), hunting);
    let table = table_of(s, of);
    let matching = |t: Record| row_matches(s, of.by@, row, found, t);
    let values_of = |r: Record| Seq::new(held.len(), |i: int| one(cell(r, of.taken@[i].0@)));
    // The project, as a `map`.
    lemma_dressed_plan(proj_j, proj_bare, p);
    lemma_map_of(proj_bare, keep_j, held, Some(empty), p);
    let keep_p = *p->Map_input;
    let kept_at = here.part(0);
    // The `keep`.
    lemma_dressed_plan(keep_j, keep_bare, keep_p);
    // The `filter` below it.
    let filtered_at = kept_at.part(0);
    let filt_p = keep_input(keep_bare, filt_j, count, order, keep_p);
    lemma_dressed_plan(filt_j, filt_bare, filt_p);
    let ref_p = *filt_p->Filter_input;
    let read_at = filtered_at.part(0);
    lemma_dressed_plan(ref_j, ref_bare, ref_p);
    reveal_strlit("node");
    reveal_strlit("name");
    reveal_strlit("columns");
    assert("name"@[0] == 'n' && "node"@[1] == 'o' && "name"@[1] == 'a');
    assert("columns"@.len() == 7);
    let parts = seq![("name"@, formal::Json::Str(of.table@)), ("columns"@, each(columns))];
    lemma_node(ref_bare, "reference"@, parts);
    assert(parts[0].0 == "name"@ && parts[1].0 == "columns"@);
    lemma_reference_says(ref_bare, ref_p);
    reference_is(w, ref_p, read_at);
    assert(ref_p->Reference_name == of.table@);
    let all = gives_table(w, ref_p, read_at)->Ok_0;
    assert(all == unbacked(table));
    // The rows that match.
    assert(says(meets.formal(), filt_p->Filter_condition));
    assert forall|x: Scope| within(x, filtered_at) && true implies #[trigger] tells(
        w,
        filt_p->Filter_condition,
        x,
        matching(x.row),
    ) by {
        assert(plain(x));
        assert forall|k: int| 0 <= k < of.by@.len() implies #[trigger] x.params.contains_pair(
            param(k),
            key_values(s, of.by@, found, row)[k],
        ) by {
            assert(here.params.contains_pair(param(k), key_values(s, of.by@, found, row)[k]));
        }
        assert(true_when(w, meets, x, row_matches(s, of.by@, row, found, x.row)));
    }
    lemma_filter_on(w, filt_p, filtered_at, matching, |r: Record| true);
    let some = gives_table(w, filt_p, filtered_at)->Ok_0;
    let from = lemma_kept_from(all, matching);
    assert(some == crate::told::kept(all, matching));
    // Which key is the last network one.
    let n = of.by@.len() as int;
    let c = last_network(of.by@, n);
    lemma_last_network(of.by@, n);
    assert(ranged_by(order, of.by@, n));
    let column: Text = if c >= 0 {
        of.by@[c].column@
    } else {
        Seq::empty()
    };
    let ranged = exists|i: int| #[trigger] last_range(of.by@, i);
    let last = choose|i: int| #[trigger] last_range(of.by@, i);
    assert(ranged == (c >= 0) && (c >= 0 ==> last == c)) by {
        assert forall|i: int| #[trigger] last_range(of.by@, i) implies i == c by {
            assert(of.by@[i].how is Cidr);
            if i < c {
                assert(!(of.by@[c].how is Cidr));
            }
            if c < i {
                assert(!(of.by@[i].how is Cidr));
            }
        }
        if c >= 0 {
            assert(last_range(of.by@, c));
        }
    }
    assert(ranged == (order.0@.len() > 0));
    // The family of the address that the network key compares.
    let six = family(one(value(on(s, row, found), of.by@[c].value)));
    if c >= 0 {
        assert forall|i: int| 0 <= i < some.len() implies {
            &&& is_range(one(cell((#[trigger] some[i]).row, column)))
            &&& prefix_length(cell(some[i].row, column)) == capped(
                code_length(one(cell(some[i].row, column))),
                six,
            )
        } by {
            assert(matching(some[i].row));
            let q = on(s, row, found);
            assert(of.by@[c].how is Cidr);
            lemma_matched_range(
                s,
                case_of(q, false),
                value(q, of.by@[c].value),
                cell(some[i].row, column),
            );
        }
    }
    lemma_one_kept(w, keep_p, kept_at, keep_bare, filt_j, count, order, column);
    let one_of = gives_table(w, keep_p, kept_at)->Ok_0;
    // The project of what is kept.
    assert forall|x: Scope, i: int|
        within(x, here) && true && 0 <= i < p->Map_set.len() implies #[trigger] gives(
        w,
        p->Map_set[i].1,
        x,
        values_of(x.row)[i],
    ) by {
        assert(worth(w, held[i].1, x, one(cell(x.row, of.taken@[i].0@))));
        assert(says_term(held[i].1.formal(), p->Map_set[i].1));
    }
    lemma_map_on(w, p, here, values_of, |r: Record| true);
    let out = gives_table(w, p, here)->Ok_0;
    if forall|j: int|
        0 <= j < table.len() ==> !row_matches(s, of.by@, row, found, #[trigger] table[j]) {
        if some.len() > 0 {
            assert(some[0] == all[from[0]]);
            assert(matching(some[0].row));
            assert(all[from[0]].row == table[from[0]]);
        }
        assert(one_of.len() == 0);
        assert(out.len() == 0);
    } else {
        let j0 = choose|j: int|
            0 <= j < table.len() && row_matches(s, of.by@, row, found, #[trigger] table[j]);
        assert(all[j0].row == table[j0]);
        assert(matching(all[j0].row));
        assert(from.contains(j0));
        assert(some.len() > 0);
        let m = choose|m: int|
            0 <= m < some.len() && one_of == seq![#[trigger] some[m]] && (order.0@.len() > 0
                ==> forall|i: int|
                0 <= i < some.len() ==> code_length(one(cell((#[trigger] some[i]).row, column)))
                    <= code_length(one(cell(some[m].row, column))));
        let j = from[m];
        assert(some[m] == all[j]);
        assert(all[j].row == table[j]);
        assert(matching(some[m].row));
        assert forall|other: int|
            0 <= other < table.len() && #[trigger] row_matches(s, of.by@, row, found, table[other])
                && ranged implies prefix_length(cell(table[other], of.by@[last].column@))
            <= prefix_length(cell(table[j], of.by@[last].column@)) by {
            assert(all[other].row == table[other]);
            assert(matching(all[other].row));
            assert(from.contains(other));
            let i = choose|i: int| 0 <= i < from.len() && from[i] == other;
            assert(some[i] == all[other]);
            assert(column == of.by@[last].column@);
            assert(code_length(one(cell(some[i].row, column))) <= code_length(
                one(cell(some[m].row, column)),
            ));
        }
        assert(taken_row(s, of, row, found, j));
        let t = one_of[0];
        let want = Tuple { row: hidden_row(of, table[j]), behind: Set::empty() };
        let set = p->Map_set;
        let keep = p->Map_keep;
        let drop = p->Map_drop;
        let names = Seq::new(of.taken@.len(), |i: int| hidden(i));
        let values = Seq::new(of.taken@.len(), |i: int| one(cell(table[j], of.taken@[i].0@)));
        assert(values_of(t.row) =~= values);
        assert(Seq::new(set.len(), |i: int| (set[i].0, values_of(t.row)[i]))
            =~= super::rows_told::set_record(names, values)) by {
            assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 == hidden(i) by {
                assert(held[i].0@ == hidden(i));
            }
        }
        lemma_project_row(t.row, keep, drop, set, values_of(t.row), names, values);
        assert(out =~= seq![want]);
    }
}

/// A `map` is read with its names, and with what stays.
proof fn lemma_map_of(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    keep: Option<Seq<String>>,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "map"@,
            map_members(
                from,
                set,
                match keep {
                    Some(k) => Some(k),
                    None => None,
                },
            ),
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input, set: built, keep: k, drop } && {
            &&& says_plan(from, *input)
            &&& built.len() == set.len()
            &&& forall|i: int|
                0 <= i < built.len() ==> (#[trigger] built[i]).0 == set[i].0@ && says_term(
                    set[i].1.formal(),
                    built[i].1,
                )
            &&& drop.names.len() == 0 && drop.like.len() == 0
            &&& match keep {
                Some(names) => names.len() == 0 ==> (k matches Some(of) && of.names.len() == 0
                    && of.like.len() == 0),
                None => k is None,
            }
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    assert("input"@.len() == 5 && "node"@.len() == 4 && "set"@.len() == 3 && "keep"@.len() == 4);
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    assert("keep_like"@.len() == 9 && "drop_like"@.len() == 9);
    assert("keep_like"@[0] == 'k' && "drop_like"@[0] == 'd');
    let members = map_members(from, set, keep);
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    assert(get(j, "input"@) == Some(from));
    assert(get(j, "set"@) == Some(each_pair(set)));
    if keep is Some {
        assert(members[2].0 == "keep"@);
        assert(get(j, "keep"@) == Some(each(keep->0)));
    } else {
        assert(get(j, "keep"@) is None);
    }
    assert(get(j, "keep_like"@) is None);
    assert(get(j, "drop"@) is None);
    assert(get(j, "drop_like"@) is None);
    lemma_map_says(j, p);
    if let means::Plan::Map { input, set: built, keep: k, drop } = p {
        let all = each_pair(set)->List_0;
        assert(built.len() == set.len());
        assert forall|i: int| 0 <= i < built.len() implies (#[trigger] built[i]).0 == set[i].0@
            && says_term(set[i].1.formal(), built[i].1) by {
            assert(all[i] == pair(set[i]));
        }
        assert(drop.names =~= Seq::empty() && drop.like =~= Seq::empty());
        if let Some(names) = keep {
            if names.len() == 0 {
                assert(each(names)->List_0 =~= Seq::empty());
                assert(k->0.names =~= Seq::empty() && k->0.like =~= Seq::empty());
            }
        }
    }
}

/// The input of the `keep`.
proof fn keep_input(
    j: formal::Json,
    from: formal::Json,
    count: formal::Json,
    order: Order,
    p: means::Plan,
) -> (input: means::Plan)
    requires
        is_node(
            j,
            "keep"@,
            seq![
                ("input"@, from),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input: i, .. } && input == *i,
        says_plan(from, input),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("order");
    let members = seq![
        ("input"@, from),
        ("n"@, count),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ];
    assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3);
    assert("order"@.len() == 5);
    lemma_node(j, "keep"@, members);
    assert(members[0].0 == "input"@);
    assert(get(j, "input"@) == Some(from));
    lemma_keep_says(j, p);
    *p->Keep_input
}

/// The rows that a filter keeps, and which of its rows they are.
proof fn lemma_kept_from(rows: Tuples, keep: spec_fn(Record) -> bool) -> (from: Seq<int>)
    ensures
        from.len() == crate::told::kept(rows, keep).len(),
        forall|i: int|
            0 <= i < from.len() ==> 0 <= #[trigger] from[i] < rows.len() && crate::told::kept(
                rows,
                keep,
            )[i] == rows[from[i]] && keep(rows[from[i]].row),
        forall|j: int| 0 <= j < rows.len() && keep(#[trigger] rows[j].row) ==> from.contains(j),
    decreases rows.len(),
{
    reveal(Seq::filter);
    if rows.len() == 0 {
        assert(crate::told::kept(rows, keep) =~= Seq::<Tuple>::empty());
        Seq::empty()
    } else {
        let less = rows.drop_last();
        let before = lemma_kept_from(less, keep);
        let n = rows.len() - 1;
        let from = if keep(rows.last().row) {
            before.push(n)
        } else {
            before
        };
        assert(crate::told::kept(rows, keep) =~= if keep(rows.last().row) {
            crate::told::kept(less, keep).push(rows.last())
        } else {
            crate::told::kept(less, keep)
        });
        assert forall|i: int| 0 <= i < from.len() implies 0 <= #[trigger] from[i] < rows.len()
            && crate::told::kept(rows, keep)[i] == rows[from[i]] && keep(rows[from[i]].row) by {
            if i < before.len() {
                assert(from[i] == before[i]);
                assert(less[before[i]] == rows[before[i]]);
            }
        }
        assert forall|j: int|
            0 <= j < rows.len() && keep(#[trigger] rows[j].row) implies from.contains(j) by {
            if j < n {
                assert(less[j] == rows[j]);
                assert(before.contains(j));
                let i = choose|i: int| 0 <= i < before.len() && before[i] == j;
                assert(from[i] == j);
            } else {
                assert(from[before.len() as int] == j);
            }
        }
        from
    }
}

/// The family of an address or of a network.
spec fn family(v: Value) -> bool {
    match one(v) {
        Value::Ip(six, _) => six,
        Value::Str(text) => read_network(text) matches Some((six, _, _)) && six,
        _ => false,
    }
}

/// A number of the order, up to all the bits of the family.
spec fn capped(length: int, six: bool) -> int {
    if length > whole_prefix(six) {
        whole_prefix(six)
    } else {
        length
    }
}

/// A value that a network key matches is a range of the address's family, whose length is its
/// number of the order, up to all its bits.
proof fn lemma_matched_range(
    s: Hunted,
    case: opentide_semantics::words::Case,
    event: Value,
    table: Value,
)
    requires
        key_matches(s, How::Cidr, case, event, table),
    ensures
        is_range(one(table)),
        prefix_length(table) == capped(code_length(one(table)), family(one(event))),
{
    lemma_one_is_settled(table);
    lemma_one_is_settled(event);
    assert(in_network(one(one(event)), one(one(table))) is True);
}

/// What a `map` that keeps nothing of a row makes of it is what it sets of no row.
proof fn lemma_project_row(
    row: Record,
    keep: Option<means::Naming>,
    drop: means::Naming,
    set: Seq<(Text, means::Term)>,
    values: Seq<Value>,
    names: Seq<Text>,
    all: Seq<Value>,
)
    requires
        keep matches Some(of) && of.names.len() == 0 && of.like.len() == 0,
        Seq::new(set.len(), |i: int| (set[i].0, values[i])) == super::rows_told::set_record(
            names,
            all,
        ),
    ensures
        set_on(row, set, keep, drop, values) == made_of(names, None, Seq::empty(), all),
{
    lemma_nothing_stays(row, keep, drop);
    let stay = opentide_semantics::nodes::staying(row, keep, drop);
    assert(stay =~= Seq::empty());
    let empty = opentide_semantics::nodes::staying(
        Seq::empty(),
        super::rows_told::kept_only(None),
        super::rows_told::none(),
    );
    assert(empty =~= Seq::empty()) by {
        reveal(Seq::filter);
    }
}

proof fn lemma_nothing_stays(row: Record, keep: Option<means::Naming>, drop: means::Naming)
    requires
        keep matches Some(of) && of.names.len() == 0 && of.like.len() == 0,
    ensures
        opentide_semantics::nodes::staying(row, keep, drop).len() == 0,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_nothing_stays(row.drop_last(), keep, drop);
    }
}

/// The hidden columns of the row that the plan of the `apply` gives, and no other.
proof fn lemma_hidden_row(of: Lookup, table: Record, c: Text)
    ensures
        forall|i: int|
            0 <= i < of.taken@.len() && c == #[trigger] hidden(i) ==> holds(
                hidden_row(of, table),
                c,
            ) && value_at(hidden_row(of, table), c) == one(cell(table, of.taken@[i].0@)),
        (forall|i: int| 0 <= i < of.taken@.len() ==> c != #[trigger] hidden(i)) ==> !holds(
            hidden_row(of, table),
            c,
        ),
{
    let n = of.taken@.len();
    let names = Seq::new(n, |i: int| hidden(i));
    let values = Seq::new(n, |i: int| one(cell(table, of.taken@[i].0@)));
    assert forall|i: int| 0 <= i < n && c == #[trigger] hidden(i) implies holds(
        hidden_row(of, table),
        c,
    ) && value_at(hidden_row(of, table), c) == one(cell(table, of.taken@[i].0@)) by {
        assert(names[i] == c);
        assert forall|k: int| 0 <= k < names.len() && #[trigger] names[k] == c implies values[k]
            == values[i] by {
            lemma_hidden(k, i);
        }
        lemma_made_set(names, None, Seq::empty(), values, c, values[i]);
    }
    if forall|i: int| 0 <= i < n ==> c != #[trigger] hidden(i) {
        assert(!names.contains(c)) by {
            if names.contains(c) {
                let k = choose|k: int| 0 <= k < names.len() && names[k] == c;
                assert(c == hidden(k));
            }
        }
        lemma_made_unset(names, None, Seq::empty(), values, c);
    }
}

// ---- What stays of a row
/// Whether a column is one that the chain writes: a hidden one, or one of the new names.
pub open spec fn written(taken: int, new: Seq<String>, c: Text) -> bool {
    (exists|i: int| 0 <= i < taken && c == #[trigger] hidden(i)) || exists|j: int|
        0 <= j < new.len() && c == (#[trigger] new[j])@
}

/// No key of the order is read from a column that the chain writes.
proof fn lemma_key_apart(name: Text, k: int, taken: int, new: Seq<String>, c: Text)
    requires
        neat_key(name, k) || is_plain(name),
        forall|j: int| 0 <= j < new.len() ==> !#[trigger] read_from(name, new[j]@),
        read_from(name, c),
    ensures
        !written(taken, new, c),
{
    assert forall|i: int| 0 <= i < taken implies c != #[trigger] hidden(i) by {
        lemma_hidden(i, i);
        if is_ours(name) {
            assert(c == name) by {
                if c != name {
                    assert(name[c.len() as int] == '.');
                    assert(name.contains('.'));
                }
            }
            assert(!starts(name, "$lookup"@));
        } else {
            assert(is_plain(name)) by {
                if !is_plain(name) {
                    assert(neat_key(name, k));
                }
            }
            assert(c.len() > 0);
            if c != name {
                assert(name.take(c.len() as int)[0] == name[0]);
            }
            assert(c[0] == name[0]);
        }
    }
    assert forall|j: int| 0 <= j < new.len() implies c != (#[trigger] new[j])@ by {
        assert(!read_from(name, new[j]@));
    }
}

/// Rows that differ only in what the chain writes stand by the same values.
proof fn lemma_ranked_alike(s: Hunted, m: Knows, taken: int, new: Seq<String>, a: Record, b: Record)
    requires
        neat(m),
        keeps_order(m, new),
        forall|c: Text|
            !written(taken, new, c) ==> #[trigger] holds(a, c) == holds(b, c) && value_at(a, c)
                == value_at(b, c),
    ensures
        rank_of(s, m, a) == rank_of(s, m, b),
{
    match m.keys {
        Ordering::By(keys) => {
            assert forall|k: int| 0 <= k < keys.len() implies #[trigger] cell(a, keys[k].0) == cell(
                b,
                keys[k].0,
            ) by {
                assert(neat_key(keys[k].0, k));
                assert forall|c: Text| #[trigger] read_from(keys[k].0, c) implies holds(a, c)
                    == holds(b, c) && value_at(a, c) == value_at(b, c) by {
                    assert forall|j: int| 0 <= j < new.len() implies !#[trigger] read_from(
                        keys[k].0,
                        new[j]@,
                    ) by {}
                    lemma_key_apart(keys[k].0, k, taken, new, c);
                    assert(holds(a, c) == holds(b, c));
                }
                lemma_same_cell(a, b, keys[k].0);
            }
        },
        Ordering::Grouped(keys) => {
            assert forall|k: int| 0 <= k < keys.len() implies #[trigger] cell(a, keys[k].0) == cell(
                b,
                keys[k].0,
            ) by {
                assert(is_plain(keys[k].0));
                assert forall|c: Text| #[trigger] read_from(keys[k].0, c) implies holds(a, c)
                    == holds(b, c) && value_at(a, c) == value_at(b, c) by {
                    assert forall|j: int| 0 <= j < new.len() implies !#[trigger] read_from(
                        keys[k].0,
                        new[j]@,
                    ) by {}
                    lemma_key_apart(keys[k].0, k, taken, new, c);
                    assert(holds(a, c) == holds(b, c));
                }
                lemma_same_cell(a, b, keys[k].0);
            }
        },
    }
    assert(rank_of(s, m, a) =~= rank_of(s, m, b));
}

// ---- The `apply`
/// The `apply` takes for each row a row of the table.
#[verifier::spinoff_prover]
proof fn lemma_joins(
    app_bare: formal::Json,
    app_j: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    hunting: Hunting,
    of: Lookup,
    columns: Seq<String>,
    params: Seq<(String, Term)>,
    meets: Predicate,
    order: Order,
    held: Seq<(String, Term)>,
    empty: Seq<String>,
    count: formal::Json,
    ref_bare: formal::Json,
    ref_j: formal::Json,
    filt_bare: formal::Json,
    filt_j: formal::Json,
    keep_bare: formal::Json,
    keep_j: formal::Json,
    proj_bare: formal::Json,
    proj_j: formal::Json,
)
    requires
        params.len() == of.by@.len(),
        forall|k: int| 0 <= k < params.len() ==> (#[trigger] params[k]).0@ == param(k),
        forall|w: World, here: Scope, found: Seq<Value>, k: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= k
                < params.len() ==> #[trigger] worth(
                w,
                params[k].1,
                here,
                value(on(hunted(ground(w), hunting), here.row, found), of.by@[k].value),
            ),
        meets_rows(names, hunting, of.by@, meets),
        ranged_by(order, of.by@, of.by@.len() as int),
        held.len() == of.taken@.len(),
        forall|i: int|
            0 <= i < held.len() ==> (#[trigger] held[i]).0@ == hidden(i) && reads_column(
                held[i].1,
                of.taken@[i].0@,
            ),
        empty.len() == 0,
        forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(count) == Some(c) ==> c == means::Choice::Set(1nat),
        is_node(
            ref_bare,
            "reference"@,
            seq![("name"@, formal::Json::Str(of.table@)), ("columns"@, each(columns))],
        ),
        dressed(ref_j, ref_bare),
        forall|p: means::Plan| #[trigger]
            says_plan(filt_bare, p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(ref_j, *input) && says(meets.formal(), condition)),
        dressed(filt_j, filt_bare),
        is_node(
            keep_bare,
            "keep"@,
            seq![
                ("input"@, filt_j),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        dressed(keep_j, keep_bare),
        is_node(proj_bare, "map"@, map_members(keep_j, held, Some(empty))),
        dressed(proj_j, proj_bare),
        is_node(
            app_bare,
            "apply"@,
            seq![
                ("input"@, from),
                ("params"@, each_pair(params)),
                ("plan"@, proj_j),
                ("kind"@, crate::words::JoinKind::Left.formal()),
            ],
        ),
        dressed(app_j, app_bare),
    ensures
        makes(app_j, from, names, terms, joins_rows(hunting, of)),
{
    let does = joins_rows(hunting, of);
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && plain(at) && says_plan(app_j, p) && found_at(
            w,
            terms,
            found,
        ) implies #[trigger] super::flows::made_at(w, p, at, from, found, does) by {
        lemma_dressed_plan(app_j, app_bare, p);
        lemma_apply_of(app_bare, from, params, proj_j, p);
        let s = hunted(ground(w), hunting);
        let values = |row: Record| key_values(s, of.by@, found, row);
        let good = |row: Record| true;
        let input = *p->Apply_input;
        let sets = p->Apply_params;
        assert forall|here: Scope, k: int|
            within(here, at) && good(here.row) && 0 <= k < sets.len() implies #[trigger] gives(
            w,
            sets[k].1,
            here,
            values(here.row)[k],
        ) by {
            assert(plain(here) && found_at(w, terms, found));
            assert(worth(w, params[k].1, here, value(on(s, here.row, found), of.by@[k].value)));
            assert(says_term(params[k].1.formal(), sets[k].1));
        }
        lemma_apply_runs(w, p, at, values, good);
        if let Ok(rows) = gives_table(w, input, at.part(0)) {
            let plan = *p->Apply_plan;
            let table = table_of(s, of);
            let got = |i: int|
                run_gives(w, plan, at, i, rows[i], passed_in(sets, values(rows[i].row)), true);
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] got(i) matches Ok(given)
                && given.len() == 1 && joined_row(s, of, found, rows[i].row, given[0].row)) by {
                let t = rows[i];
                let given = passed_in(sets, values(t.row));
                let there = run_place(at, i, t.row, given);
                assert(plain(there));
                let named = Seq::new(sets.len(), |k: int| (sets[k].0, values(t.row)[k]));
                assert forall|a: int, b: int| 0 <= a < b < named.len() implies (
                #[trigger] named[a]).0 != (#[trigger] named[b]).0 by {
                    assert(params[a].0@ == param(a) && params[b].0@ == param(b));
                    lemma_nth("k"@, a as nat);
                    lemma_nth("k"@, b as nat);
                }
                lemma_passed(named);
                assert forall|k: int|
                    0 <= k < of.by@.len() implies #[trigger] there.params.contains_pair(
                    param(k),
                    values(t.row)[k],
                ) by {
                    assert(params[k].0@ == param(k));
                    assert(named[k] == (param(k), values(t.row)[k]));
                    assert(given == over(Seq::empty(), named));
                    assert(as_map(given).contains_pair(param(k), values(t.row)[k]));
                }
                lemma_inner(
                    w,
                    plan,
                    there,
                    names,
                    hunting,
                    of,
                    found,
                    t.row,
                    columns,
                    meets,
                    order,
                    held,
                    empty,
                    count,
                    ref_bare,
                    ref_j,
                    filt_bare,
                    filt_j,
                    keep_bare,
                    keep_j,
                    proj_bare,
                    proj_j,
                );
                let inner = gives_table(w, plan, there)->Ok_0;
                if forall|j: int|
                    0 <= j < table.len() ==> !row_matches(
                        s,
                        of.by@,
                        t.row,
                        found,
                        #[trigger] table[j],
                    ) {
                    assert(inner.len() == 0);
                    assert(laid(t, inner, true) =~= seq![t]);
                } else {
                    let j = choose|j: int| #[trigger]
                        taken_row(s, of, t.row, found, j) && inner == seq![
                            Tuple { row: hidden_row(of, table[j]), behind: Set::empty() },
                        ];
                    assert(laid(t, inner, true) =~= seq![
                        Tuple { row: merged(t.row, hidden_row(of, table[j])), ..t },
                    ]) by {
                        assert(t.behind.union(Set::empty()) =~= t.behind);
                    }
                    assert(joined_row(
                        s,
                        of,
                        found,
                        t.row,
                        merged(t.row, hidden_row(of, table[j])),
                    ));
                }
            }
            let ends = Seq::new(rows.len(), |i: int| got(i)->Ok_0[0]);
            let want = Seq::new(rows.len(), |i: int| seq![ends[i]]);
            assert forall|i: int| 0 <= i < rows.len() implies #[trigger] got(i) == Ok::<
                Tuples,
                Stop,
            >(want[i]) by {
                assert(got(i)->Ok_0 =~= want[i]);
            }
            lemma_each_gives(rows.len(), got, want);
            assert(want.take(rows.len() as int) =~= want);
            lemma_flat_ones(ends);
            let run = |i: int|
                run_gives(w, plan, at, i, rows[i], passed_in(sets, values(rows[i].row)), true);
            each_row_same(rows.len(), run, got);
            assert(gives_table(w, p, at) == Ok::<Tuples, Stop>(ends));
            assert forall|i: int| 0 <= i < rows.len() implies joined_row(
                s,
                of,
                found,
                rows[i].row,
                #[trigger] ends[i].row,
            ) by {
                assert(got(i) == Ok::<Tuples, Stop>(want[i]));
            }
            assert(does(w, found, rows, ends));
        }
        assert(says_plan(from, input) && gives_table(w, input, at.part(0)) == gives_table(
            w,
            input,
            at.part(0),
        ));
    }
}

/// Rows that stand one each are the rows.
proof fn lemma_flat_ones<T>(of: Seq<T>)
    ensures
        Seq::new(of.len(), |i: int| seq![of[i]]).flatten() == of,
    decreases of.len(),
{
    let ones = Seq::new(of.len(), |i: int| seq![of[i]]);
    if of.len() == 0 {
        assert(ones.flatten() =~= of);
    } else {
        let less = of.drop_last();
        let before = Seq::new(less.len(), |i: int| seq![less[i]]);
        lemma_flat_ones(less);
        before.lemma_flatten_push(seq![of.last()]);
        assert(before.push(seq![of.last()]) =~= ones);
        assert(less + seq![of.last()] =~= of);
    }
}

/// An `apply` is read with its names.
proof fn lemma_apply_of(
    j: formal::Json,
    from: formal::Json,
    params: Seq<(String, Term)>,
    plan: formal::Json,
    p: means::Plan,
)
    requires
        is_node(
            j,
            "apply"@,
            seq![
                ("input"@, from),
                ("params"@, each_pair(params)),
                ("plan"@, plan),
                ("kind"@, crate::words::JoinKind::Left.formal()),
            ],
        ),
        says_plan(j, p),
    ensures
        p matches means::Plan::Apply { input, params: built, plan: inner, left, max, past } && {
            &&& says_plan(from, *input)
            &&& says_plan(plan, *inner)
            &&& left
            &&& max is None
            &&& built.len() == params.len()
            &&& forall|i: int|
                0 <= i < built.len() ==> (#[trigger] built[i]).0 == params[i].0@ && says_term(
                    params[i].1.formal(),
                    built[i].1,
                )
        },
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("params");
    reveal_strlit("plan");
    reveal_strlit("kind");
    reveal_strlit("max");
    reveal_strlit("past");
    assert("node"@.len() == 4 && "input"@.len() == 5 && "params"@.len() == 6);
    assert("plan"@.len() == 4 && "kind"@.len() == 4 && "max"@.len() == 3 && "past"@.len() == 4);
    assert("node"@[0] == 'n' && "plan"@[0] == 'p' && "kind"@[0] == 'k' && "past"@[0] == 'p');
    assert("past"@[1] == 'a' && "plan"@[1] == 'l');
    let kind = crate::words::JoinKind::Left;
    let members = seq![
        ("input"@, from),
        ("params"@, each_pair(params)),
        ("plan"@, plan),
        ("kind"@, kind.formal()),
    ];
    lemma_node(j, "apply"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "params"@ && members[2].0 == "plan"@
        && members[3].0 == "kind"@);
    assert(get(j, "input"@) == Some(from));
    assert(get(j, "params"@) == Some(each_pair(params)));
    assert(get(j, "plan"@) == Some(plan));
    assert(get(j, "kind"@) == Some(kind.formal()));
    assert(get(j, "max"@) is None);
    assert(get(j, "past"@) is None);
    lemma_apply_says(j, p);
    if let means::Plan::Apply { input, params: built, plan: inner, left, max, past } = p {
        let all = each_pair(params)->List_0;
        assert(built.len() == params.len());
        assert forall|i: int| 0 <= i < built.len() implies (#[trigger] built[i]).0 == params[i].0@
            && says_term(params[i].1.formal(), built[i].1) by {
            assert(all[i] == pair(params[i]));
        }
        kind.lemma_reads();
    }
}

// ---- The chain
/// The chain makes of the table what `lookup` does.
#[verifier::spinoff_prover]
pub proof fn lemma_lookup(
    to: formal::Json,
    out_bare: formal::Json,
    app_j: formal::Json,
    app_bare: formal::Json,
    cleared_j: formal::Json,
    cleared_bare: formal::Json,
    shielded: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    hunting: Hunting,
    stage: Stage,
    of: Lookup,
    k: Knows,
    l: Knows,
    m: Knows,
    new: Seq<String>,
    columns: Seq<String>,
    params: Seq<(String, Term)>,
    meets: Predicate,
    order: Order,
    cleared: Seq<(String, Term)>,
    held: Seq<(String, Term)>,
    out: Seq<(String, Term)>,
    empty: Seq<String>,
    count: formal::Json,
    ref_bare: formal::Json,
    ref_j: formal::Json,
    filt_bare: formal::Json,
    filt_j: formal::Json,
    keep_bare: formal::Json,
    keep_j: formal::Json,
    proj_bare: formal::Json,
    proj_j: formal::Json,
)
    requires
        windows_read(stage.windows@),
        stage.does == Does::Lookup(of),
        of.by@.len() > 0,
        !super::meaning::rows::unusable(new_names(of)),
        neat(m),
        new.len() == of.taken@.len(),
        forall|i: int| 0 <= i < new.len() ==> (#[trigger] new[i])@ == of.taken@[i].1@,
        keeps_order(m, new),
        makes(wide, from, names, terms, widens(hunting, stage.windows@, k, l)),
        makes(shielded, wide, names, terms, puts_beside(hunting, l, m)),
        cleared.len() == of.taken@.len(),
        forall|i: int|
            0 <= i < cleared.len() ==> (#[trigger] cleared[i]).0@ == hidden(i) && worth_missing(
                cleared[i].1,
            ),
        is_node(cleared_bare, "map"@, map_members(shielded, cleared, None)),
        dressed(cleared_j, cleared_bare),
        out.len() == of.taken@.len(),
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] out[i]).0@ == of.taken@[i].1@ && reads_column(
                out[i].1,
                hidden(i),
            ),
        is_node(out_bare, "map"@, map_members(app_j, out, None)),
        dressed(to, out_bare),
        params.len() == of.by@.len(),
        forall|k: int| 0 <= k < params.len() ==> (#[trigger] params[k]).0@ == param(k),
        forall|w: World, here: Scope, found: Seq<Value>, k: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= k
                < params.len() ==> #[trigger] worth(
                w,
                params[k].1,
                here,
                value(on(hunted(ground(w), hunting), here.row, found), of.by@[k].value),
            ),
        meets_rows(names, hunting, of.by@, meets),
        ranged_by(order, of.by@, of.by@.len() as int),
        held.len() == of.taken@.len(),
        forall|i: int|
            0 <= i < held.len() ==> (#[trigger] held[i]).0@ == hidden(i) && reads_column(
                held[i].1,
                of.taken@[i].0@,
            ),
        empty.len() == 0,
        forall|c: means::Choice<nat>| #[trigger]
            opentide_semantics::form::count(count) == Some(c) ==> c == means::Choice::Set(1nat),
        is_node(
            ref_bare,
            "reference"@,
            seq![("name"@, formal::Json::Str(of.table@)), ("columns"@, each(columns))],
        ),
        dressed(ref_j, ref_bare),
        forall|p: means::Plan| #[trigger]
            says_plan(filt_bare, p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(ref_j, *input) && says(meets.formal(), condition)),
        dressed(filt_j, filt_bare),
        is_node(
            keep_bare,
            "keep"@,
            seq![
                ("input"@, filt_j),
                ("n"@, count),
                ("per"@, each(Seq::<Term>::empty())),
                ("order"@, order.formal()),
            ],
        ),
        dressed(keep_j, keep_bare),
        is_node(proj_bare, "map"@, map_members(keep_j, held, Some(empty))),
        dressed(proj_j, proj_bare),
        is_node(
            app_bare,
            "apply"@,
            seq![
                ("input"@, cleared_j),
                ("params"@, each_pair(params)),
                ("plan"@, proj_j),
                ("kind"@, crate::words::JoinKind::Left.formal()),
            ],
        ),
        dressed(app_j, app_bare),
    ensures
        makes(to, from, names, terms, commands(hunting, stage, k, after_knows(m, stage.does))),
        neat(after_knows(m, stage.does)),
        forall|before: Flow| !is_box(stage, before),
{
    let taken = of.taken@.len() as int;
    let after = after_knows(m, stage.does);
    assert(forall|before: Flow| !is_box(stage, before));
    assert(neat(after));
    // The windows, what is copied of the order, and the emptied columns widen the table.
    lemma_widened(shielded, wide, from, names, terms, hunting, stage, k, l, m);
    let clear = clears(taken);
    let missings = |w: World, found: Seq<Value>, row: Record|
        Seq::new(taken as nat, |i: int| Value::Missing);
    assert(terms_worth(names, terms, cleared, missings)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= i
                < cleared.len() implies #[trigger] worth(
            w,
            cleared[i].1,
            here,
            missings(w, found, here.row)[i],
        ) by {
            assert(worth(w, cleared[i].1, here, Value::Missing));
        }
    }
    assert(names_set(cleared) =~= Seq::new(taken as nat, |i: int| hidden(i)));
    lemma_rows_map(cleared_bare, shielded, names, terms, cleared, None, missings, clear);
    lemma_placed(cleared_j, cleared_bare, shielded, names, terms, mapped_by(clear));
    let wider = widens(hunting, stage.windows@, k, m);
    let emptied = |w: World, found: Seq<Value>, rows: Tuples, end: Tuples|
        widens(hunting, stage.windows@, k, m)(w, found, rows, end) && hidden_missing(taken, end);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, end: Tuples|
        carries(w, names) && #[trigger] wider(w, found, rows, some) && #[trigger] mapped_by(clear)(
            w,
            found,
            some,
            end,
        ) implies emptied(w, found, rows, end) by {
        let s = hunted(ground(w), hunting);
        lemma_cleared_beside(s, m, taken, w, found, some);
        assert forall|i: int| 0 <= i < stage.windows@.len() implies !is_ours(
            (#[trigger] stage.windows@[i]).column@,
        ) by {
            assert(starts(stage.windows@[i].column@, "$table"@));
        }
        lemma_widened_beside(s, stage.windows@, found, k, m, m, rows, some, end);
        assert forall|i: int| 0 <= i < end.len() implies forall|h: int|
            0 <= h < taken ==> holds(#[trigger] end[i].row, #[trigger] hidden(h)) && value_at(
                end[i].row,
                hidden(h),
            ) == Value::Missing by {
            assert forall|h: int| 0 <= h < taken implies holds(end[i].row, #[trigger] hidden(h))
                && value_at(end[i].row, hidden(h)) == Value::Missing by {
                let all = Seq::new(taken as nat, |i: int| hidden(i));
                let values = Seq::new(taken as nat, |i: int| Value::Missing);
                assert(all[h] == hidden(h));
                assert forall|a: int|
                    0 <= a < all.len() && #[trigger] all[a] == hidden(h) implies values[a]
                    == Value::Missing by {}
                lemma_made_set(all, None, some[i].row, values, hidden(h), Value::Missing);
            }
        }
    }
    lemma_then(cleared_j, shielded, from, names, terms, wider, mapped_by(clear), emptied);
    // The `apply`, and the names.
    lemma_joins(
        app_bare,
        app_j,
        cleared_j,
        names,
        terms,
        hunting,
        of,
        columns,
        params,
        meets,
        order,
        held,
        empty,
        count,
        ref_bare,
        ref_j,
        filt_bare,
        filt_j,
        keep_bare,
        keep_j,
        proj_bare,
        proj_j,
    );
    let naming = names_rows(of);
    let read = |w: World, found: Seq<Value>, row: Record|
        Seq::new(of.taken@.len(), |i: int| one(cell(row, hidden(i))));
    assert(terms_worth(names, terms, out, read)) by {
        assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
            carries(w, names) && plain(here) && #[trigger] found_at(w, terms, found) && 0 <= i
                < out.len() implies #[trigger] worth(
            w,
            out[i].1,
            here,
            read(w, found, here.row)[i],
        ) by {
            assert(worth(w, out[i].1, here, one(cell(here.row, hidden(i)))));
        }
    }
    assert(names_set(out) =~= new_names(of));
    lemma_rows_map(out_bare, app_j, names, terms, out, None, read, naming);
    lemma_placed(to, out_bare, app_j, names, terms, mapped_by(naming));
    let both = |w: World, found: Seq<Value>, rows: Tuples, end: Tuples|
        exists|some: Tuples| #[trigger]
            joins_rows(hunting, of)(w, found, rows, some) && end == mapped(
                some,
                |row: Record| naming(w, found, row),
            );
    lemma_then(
        to,
        app_j,
        cleared_j,
        names,
        terms,
        joins_rows(hunting, of),
        mapped_by(naming),
        both,
    );
    let whole = commands(hunting, stage, k, after);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, wide_rows: Tuples, end: Tuples|
        carries(w, names) && #[trigger] emptied(w, found, rows, wide_rows) && #[trigger] both(
            w,
            found,
            wide_rows,
            end,
        ) implies whole(w, found, rows, end) by {
        let s = hunted(ground(w), hunting);
        let some = choose|some: Tuples| #[trigger]
            joins_rows(hunting, of)(w, found, wide_rows, some) && end == mapped(
                some,
                |row: Record| naming(w, found, row),
            );
        assert forall|i: int| 0 <= i < end.len() implies (#[trigger] end[i]).row == naming(
            w,
            found,
            some[i].row,
        ) by {}
        lemma_looked(s, of, found, m, after, new, wide_rows, some, end);
        let wide_f = flow_of(s, m, wide_rows);
        assert(super::meaning::a_table(wide_f));
    }
    lemma_then(to, cleared_j, from, names, terms, emptied, both, whole);
}

/// Whether every row has the hidden columns, with nothing in them.
pub open spec fn hidden_missing(taken: int, rows: Tuples) -> bool {
    forall|i: int|
        0 <= i < rows.len() ==> forall|h: int|
            0 <= h < taken ==> holds(#[trigger] rows[i].row, #[trigger] hidden(h)) && value_at(
                rows[i].row,
                hidden(h),
            ) == Value::Missing
}

/// The rows that the `apply` gives, with their columns named, are what `lookup` makes of the
/// table.
proof fn lemma_looked(
    s: Hunted,
    of: Lookup,
    found: Seq<Value>,
    m: Knows,
    after: Knows,
    new: Seq<String>,
    rows: Tuples,
    some: Tuples,
    end: Tuples,
)
    requires
        !super::meaning::rows::unusable(new_names(of)),
        neat(m),
        after == after_knows(m, Does::Lookup(of)),
        new.len() == of.taken@.len(),
        forall|i: int| 0 <= i < new.len() ==> (#[trigger] new[i])@ == of.taken@[i].1@,
        keeps_order(m, new),
        hidden_missing(of.taken@.len() as int, rows),
        some.len() == rows.len(),
        forall|i: int|
            0 <= i < rows.len() ==> joined_row(s, of, found, rows[i].row, #[trigger] some[i].row),
        end.len() == some.len(),
        forall|i: int|
            0 <= i < end.len() ==> (#[trigger] end[i]).row == made_of(
                new_names(of),
                None,
                some[i].row,
                Seq::new(of.taken@.len(), |k: int| one(cell(some[i].row, hidden(k)))),
            ),
    ensures
        looked_up(s, of, found, flow_of(s, m, rows), flow_of(s, after, end)),
{
    let (wide, last) = (flow_of(s, m, rows), flow_of(s, after, end));
    let names = new_names(of);
    let n = of.taken@.len() as int;
    assert(ways_of(s, after) =~= ways_of(s, m));
    let stamped = exists|i: int|
        0 <= i < of.taken@.len() && (#[trigger] of.taken@[i]).1@ == "timestamp"@;
    assert(after.defined.contains("timestamp"@) == (m.defined.contains("timestamp"@) || stamped))
        by {
        assert(after.defined == m.defined.union(names.to_set()));
        if stamped {
            let i = choose|i: int|
                0 <= i < of.taken@.len() && (#[trigger] of.taken@[i]).1@ == "timestamp"@;
            assert(names[i] == "timestamp"@);
        }
        if names.to_set().contains("timestamp"@) {
            let i = choose|i: int| 0 <= i < names.len() && names[i] == "timestamp"@;
            assert(of.taken@[i].1@ == "timestamp"@);
        }
    }
    assert forall|i: int| 0 <= i < wide.rows.len() implies (#[trigger] last.rows[i]).rank
        == wide.rows[i].rank && enriched(s, of, found, wide.rows[i].cols, last.rows[i].cols) by {
        let before = rows[i].row;
        let joined = some[i].row;
        let named = end[i].row;
        let values = Seq::new(of.taken@.len(), |k: int| one(cell(joined, hidden(k))));
        let table = table_of(s, of);
        // Which row of the table it takes, and what the hidden columns hold then.
        let from: Option<Record> = if joined == before && forall|j: int|
            0 <= j < table.len() ==> !row_matches(s, of.by@, before, found, #[trigger] table[j]) {
            None
        } else {
            let j = choose|j: int| #[trigger]
                taken_row(s, of, before, found, j) && joined == merged(
                    before,
                    hidden_row(of, table[j]),
                );
            Some(table[j])
        };
        assert forall|k: int| 0 <= k < n implies #[trigger] values[k] == match from {
            Some(row) => one(cell(row, of.taken@[k].0@)),
            None => Value::Missing,
        } by {
            let h = hidden(k);
            lemma_hidden(k, k);
            assert(holds(before, h) && value_at(before, h) == Value::Missing);
            if let Some(row) = from {
                lemma_hidden_row(of, row, h);
                lemma_merged(before, hidden_row(of, row), h);
                assert(value_at(joined, h) == one(cell(row, of.taken@[k].0@)));
                lemma_plain_cell(joined, h);
                lemma_one_is_settled(cell(row, of.taken@[k].0@));
            } else {
                lemma_plain_cell(joined, h);
            }
        }
        // What is not written is as it was.
        assert forall|c: Text| !written(n, new, c) implies #[trigger] holds(named, c) == holds(
            before,
            c,
        ) && value_at(named, c) == value_at(before, c) by {
            assert(!names.contains(c)) by {
                if names.contains(c) {
                    let k = choose|k: int| 0 <= k < names.len() && names[k] == c;
                    assert(new[k]@ == c);
                }
            }
            lemma_made_unset(names, None, joined, values, c);
            if let Some(row) = from {
                assert forall|k: int| 0 <= k < of.taken@.len() implies c != #[trigger] hidden(
                    k,
                ) by {}
                lemma_hidden_row(of, row, c);
                lemma_merged(before, hidden_row(of, row), c);
            }
        }
        lemma_ranked_alike(s, m, n, new, named, before);
        assert(rank_of(s, after, named) =~= rank_of(s, m, named));
        assert forall|name: Text| seen(name) implies #[trigger] value_at(named, name) == if exists|
            k: int,
        | #[trigger]
            takes_at(of.taken@, name, k) {
            match from {
                Some(row) => one(
                    cell(row, of.taken@[choose|k: int| #[trigger] takes_at(of.taken@, name, k)].0@),
                ),
                None => Value::Missing,
            }
        } else {
            value_at(before, name)
        } by {
            if exists|k: int| #[trigger] takes_at(of.taken@, name, k) {
                let k = choose|k: int| #[trigger] takes_at(of.taken@, name, k);
                assert(names[k] == name);
                assert forall|a: int|
                    0 <= a < names.len() && #[trigger] names[a] == name implies values[a]
                    == values[k] by {
                    if a < k {
                        assert(names[a] != names[k]);
                    }
                    if k < a {
                        assert(names[k] != names[a]);
                    }
                }
                lemma_made_set(names, None, joined, values, name, values[k]);
            } else {
                assert(!names.contains(name)) by {
                    if names.contains(name) {
                        let k = choose|k: int| 0 <= k < names.len() && names[k] == name;
                        assert(of.taken@[k].1@ == name);
                        assert forall|j: int| k < j < of.taken@.len() implies (
                        #[trigger] of.taken@[j]).1@ != name by {
                            assert(names[k] != names[j]);
                        }
                        assert(takes_at(of.taken@, name, k));
                    }
                }
                assert(!written(n, new, name)) by {
                    assert forall|k: int| 0 <= k < n implies name != #[trigger] hidden(k) by {
                        lemma_hidden(k, k);
                    }
                    assert forall|j: int| 0 <= j < new.len() implies name != (
                    #[trigger] new[j])@ by {
                        assert(names[j] == new[j]@);
                    }
                }
                assert(holds(named, name) == holds(before, name));
            }
        }
        assert(taken_from(of.taken@, from, before, named));
        match from {
            Some(row) => {
                let j = choose|j: int| #[trigger]
                    taken_row(s, of, before, found, j) && joined == merged(
                        before,
                        hidden_row(of, table[j]),
                    );
                assert(taken_row(s, of, before, found, j));
            },
            None => {},
        }
    }
}

/// A name without a dot reads the column of its name.
proof fn lemma_plain_cell(row: Record, name: Text)
    requires
        !name.contains('.'),
        holds(row, name),
    ensures
        cell(row, name) == value_at(row, name),
{
    reveal(opentide_semantics::value::column);
}

/// The emptied columns are the lowering's own, and no key of the order.
proof fn lemma_cleared_beside(
    s: Hunted,
    m: Knows,
    taken: int,
    w: World,
    found: Seq<Value>,
    rows: Tuples,
)
    requires
        neat(m),
        taken >= 0,
    ensures
        beside(s, m, m, rows, mapped(rows, |row: Record| clears(taken)(w, found, row))),
{
    let out = mapped(rows, |row: Record| clears(taken)(w, found, row));
    let (a, b) = (flow_of(s, m, rows), flow_of(s, m, out));
    let names = Seq::new(taken as nat, |i: int| hidden(i));
    let values = Seq::new(taken as nat, |i: int| Value::Missing);
    let none = Seq::<String>::empty();
    assert(keeps_order(m, none));
    assert forall|i: int, c: Text|
        0 <= i < rows.len() && !written(taken, none, c) implies #[trigger] holds(out[i].row, c)
        == holds(rows[i].row, c) && value_at(out[i].row, c) == value_at(rows[i].row, c) by {
        assert(!names.contains(c)) by {
            if names.contains(c) {
                let k = choose|k: int| 0 <= k < names.len() && names[k] == c;
                assert(c == hidden(k));
            }
        }
        lemma_made_unset(names, None, rows[i].row, values, c);
    }
    assert forall|i: int| 0 <= i < out.len() implies (#[trigger] b.rows[i]).rank
        == a.rows[i].rank by {
        assert forall|c: Text| !written(taken, none, c) implies #[trigger] holds(out[i].row, c)
            == holds(rows[i].row, c) && value_at(out[i].row, c) == value_at(rows[i].row, c) by {}
        lemma_ranked_alike(s, m, taken, none, out[i].row, rows[i].row);
    }
    assert forall|i: int, name: Text|
        0 <= i < out.len() && !is_ours(name) implies #[trigger] value_at(out[i].row, name)
        == value_at(rows[i].row, name) by {
        assert(!written(taken, none, name)) by {
            assert forall|k: int| 0 <= k < taken implies name != #[trigger] hidden(k) by {
                lemma_hidden(k, k);
                reveal_strlit("$table");
                reveal_strlit("$agg");
                reveal_strlit("$lookup");
                reveal_strlit("$time");
                let h = hidden(k);
                assert(h.take(7)[1] == h[1]);
                assert(h[1] == 'l');
                assert(!starts(h, "$table"@)) by {
                    if starts(h, "$table"@) {
                        assert(h.take(6)[1] == h[1]);
                    }
                }
                assert(!starts(h, "$agg"@)) by {
                    if starts(h, "$agg"@) {
                        assert(h.take(4)[1] == h[1]);
                    }
                }
                assert(is_ours(h));
            }
        }
        assert(holds(out[i].row, name) == holds(rows[i].row, name));
    }
    assert(b =~= (Flow { rows: b.rows, ..a }));
}

/// The windows, and then what is set beside them, widen the table.
proof fn lemma_widened(
    to: formal::Json,
    wide: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    hunting: Hunting,
    stage: Stage,
    k: Knows,
    l: Knows,
    m: Knows,
)
    requires
        windows_read(stage.windows@),
        makes(wide, from, names, terms, widens(hunting, stage.windows@, k, l)),
        makes(to, wide, names, terms, puts_beside(hunting, l, m)),
    ensures
        makes(to, from, names, terms, widens(hunting, stage.windows@, k, m)),
{
    let windows = stage.windows@;
    let (first, then, both) = (
        widens(hunting, windows, k, l),
        puts_beside(hunting, l, m),
        widens(hunting, windows, k, m),
    );
    assert forall|i: int| 0 <= i < windows.len() implies !is_ours(
        (#[trigger] windows[i]).column@,
    ) by {
        assert(starts(windows[i].column@, "$table"@));
    }
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, end: Tuples|
        carries(w, names) && #[trigger] first(w, found, rows, some) && #[trigger] then(
            w,
            found,
            some,
            end,
        ) implies both(w, found, rows, end) by {
        lemma_widened_beside(hunted(ground(w), hunting), windows, found, k, l, m, rows, some, end);
    }
    lemma_then(to, wide, from, names, terms, first, then, both);
}

} // verus!
