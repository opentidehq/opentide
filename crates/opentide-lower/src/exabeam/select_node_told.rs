//! What the nodes of `select` give: the `map` of the columns, and the box of those
//! without a name.
//!
//! Only ghost code: a normal build has none of it.
use opentide_exabeam::statements::{Selected, Shows, Statement};
use opentide_semantics::env::{Ask, Env, Fate, Reply, Scope, Stop, Table, Tuple, as_map, each_row};
use opentide_semantics::equation::box_is;
use opentide_semantics::json::{self as formal};
use opentide_semantics::meaning::{World, added, answered, arguments, reply, said_of_one, table};
use opentide_semantics::module as means;
use opentide_semantics::text::decimal;
use opentide_semantics::value::{Record, Text, Value, below, column, in_order, one, over};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::column::Shown;
use super::column::{Column, names_of};
use super::extracted_told::{lemma_each_set, lemma_fits_there, lemma_gives_there, lemma_reads_map};
use super::given::{
    How, May, all_in_order, given, gives_so, is_below, is_read, knows, lemma_given_dressed,
    lemma_given_step, lemma_given_wider, lemma_part_is_below, lemma_same_names, lowers,
    never_stops, place_of, reads_plainly, row_alone, rows_of, setting, sorts, steps, then,
};
use super::given_told::{lemma_box_reads, lemma_one_input};
use super::meaning::{self, Asked, Named, field_of, value_of};
use super::names_told::{asked_of, lemma_asked};
use super::place::Lower;
use super::results::{self, Known, Row, Setting, asked, asked_names};
use super::select::{
    Listed, apart, column_want, is_set, keeps, listed_from, listed_name, name_among, projected,
    read_want, shown_value,
};
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Term};
use crate::made::nodes::{is_node, lemma_box_says, lemma_map_says, pairs_say};
use crate::made::{Reads, each, each_pair, lemma_there, pair, plainly, says_plan, says_term};
use crate::told::applied::{
    lemma_column_there, lemma_keys, lemma_less_map, lemma_less_over, lemma_over_in_order,
    lemma_over_map, lemma_staying_less, less, not_listed,
};
use crate::told::rows::{lemma_map_tells, set_on, within};
use crate::told::{gives, worth};
use crate::words::{BoxRows, OnFailure};

use super::select_asked_told::*;
use super::select_each_told::*;
use super::select_rows_told::*;
use super::select_sort_told::*;
use super::select_told::*;

verus! {

// ---- The node
/// The columns of a row that a `map` goes on with, before it sets its own.
pub open spec fn base_of(row: Record, keep: Option<Seq<Text>>) -> Record {
    match keep {
        Some(names) => less(row, not_listed(means::Naming { names, like: Seq::empty() })),
        None => row,
    }
}

/// Whether a row is what a `map` of these columns makes of another, asked so.
pub open spec fn mapped_row(
    row: Record,
    keep: Option<Seq<Text>>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    q: Asked,
    after: Record,
) -> bool {
    exists|pairs: Record|
        {
            &&& pairs.len() == set.len()
            &&& forall|p: int|
                0 <= p < pairs.len() ==> (#[trigger] pairs[p]).0 == set[p].0@ && one(pairs[p].1)
                    == (wants[p])(q)
            &&& after == #[trigger] over(base_of(row, keep), pairs)
        }
}

/// The rows of which each is made of the row that was read.
pub open spec fn each_of(rel: spec_fn(Setting, Record, Row) -> bool) -> spec_fn(
    Setting,
    Seq<Row>,
    Seq<Row>,
) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>|
        out.len() == before.len() && forall|i: int|
            0 <= i < before.len() ==> rel(s, before[i].row, #[trigger] out[i])
}

/// The node that keeps some columns is a `map` of those that are set.
pub proof fn lemma_reads_project(
    node: formal::Json,
    input: formal::Json,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
    p: means::Plan,
)
    requires
        says_plan(node, p),
        is_node(
            node,
            "map"@,
            seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(keep))],
        ),
    ensures
        p matches means::Plan::Map { input: q, set: made, keep: Some(kept), drop } && says_plan(
            input,
            *q,
        ) && kept.names =~= keep.map_values(|s: String| s@) && kept.like.len() == 0
            && drop.names.len() == 0 && drop.like.len() == 0 && made.len() == set.len() && forall|
            i: int,
        |
            0 <= i < set.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                made[i].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("map");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    reveal_with_fuel(opentide_semantics::canonical::member, 5);
    let members = seq![
        ("node"@, formal::Json::Str("map"@)),
        ("input"@, input),
        ("set"@, each_pair(set)),
        ("keep"@, each(keep)),
    ];
    assert(seq![("node"@, formal::Json::Str("map"@))] + seq![
        ("input"@, input),
        ("set"@, each_pair(set)),
        ("keep"@, each(keep)),
    ] =~= members);
    assert(members.drop_last() =~= seq![members[0], members[1], members[2]]);
    assert(members.drop_last().drop_last() =~= seq![members[0], members[1]]);
    assert(members.drop_last().drop_last().drop_last() =~= seq![members[0]]);
    assert(members.drop_last().drop_last().drop_last().drop_last() =~= Seq::empty());
    let get = |key: Text| opentide_semantics::canonical::get(node, key);
    assert(get("node"@) == Some(formal::Json::Str("map"@)));
    assert(get("input"@) == Some(input));
    assert(get("set"@) == Some(each_pair(set)));
    assert(get("keep"@) == Some(each(keep)));
    assert(get("keep_like"@) is None);
    assert(get("drop"@) is None);
    assert(get("drop_like"@) is None);
    lemma_map_says(node, p);
    if let means::Plan::Map { set: made, keep: kept, .. } = p {
        let all = each_pair(set)->List_0;
        assert(pairs_say(each_pair(set), made));
        assert forall|i: int| 0 <= i < set.len() implies (#[trigger] made[i]).0 == set[i].0@
            && says_term(set[i].1.formal(), made[i].1) by {
            assert(all[i] == pair(set[i]));
            let two = all[i]->List_0;
            assert(two =~= seq![formal::Json::Str(set[i].0@), set[i].1.formal()]);
        }
        let names = kept->0.names;
        let listed = each(keep)->List_0;
        assert(listed.len() == keep.len());
        assert(names =~= keep.map_values(|s: String| s@)) by {
            assert forall|i: int| 0 <= i < keep.len() implies #[trigger] listed[i]
                == formal::Json::Str(keep[i]@) by {}
        }
    }
}

/// The same of one plan and one place.
pub proof fn lemma_mapped_steps(
    of: Lower<'_, '_>,
    k: Known,
    input: formal::Json,
    node: formal::Json,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Option<Seq<String>>,
    rel: spec_fn(Setting, Record, Row) -> bool,
    p: means::Plan,
    w: World,
    at: Scope,
)
    requires
        says_plan(node, p),
        is_read(how, w, at),
        knows(*of.shown, k),
        lowers(of, how),
        wants.len() == set.len(),
        forall|i: int| 0 <= i < set.len() ==> is_set(of, (#[trigger] set[i]).1, wants[i]),
        match keep {
            Some(names) => is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(names))],
            ),
            None => is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        },
        forall|row: Record, after: Record|
            in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(keep),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                after,
            ) ==> rel(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            ),
    ensures
        p matches means::Plan::Map { input: q, .. } && says_plan(input, *q) && steps(
            (p, w, at),
            (*q, w, at.part(0)),
            by,
            into,
            setting(how, w, at),
            each_of(rel),
        ),
{
    match keep {
        Some(names) => lemma_reads_project(node, input, set, names, p),
        None => lemma_reads_map(node, input, set, p),
    }
    if let means::Plan::Map { input: q, set: made, keep: kept, drop } = p {
        let s = setting(how, w, at);
        let asked_at = |row: Record| asked(s, k, row);
        let place = |row: Record| Scope { row, ..at };
        let chosen = |i: int, row: Record|
            choose|x: Value| #[trigger]
                worth(w, set[i].1, place(row), x) && one(x) == (wants[i])(asked_at(row));
        let values = |row: Record| Seq::new(set.len(), |i: int| chosen(i, row));
        assert forall|i: int, row: Record| 0 <= i < set.len() implies {
            let x = #[trigger] chosen(i, row);
            worth(w, set[i].1, place(row), x) && one(x) == (wants[i])(asked_at(row))
        } by {
            assert(is_set(of, set[i].1, wants[i]));
            lemma_fits_there(of, k, how, w, at, row);
            assert(of.on_row(asked_at(row), w, place(row)));
        }
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < made.len() implies #[trigger] gives(
            w,
            made[i].1,
            here,
            values(here.row)[i],
        ) by {
            let x = chosen(i, here.row);
            assert(worth(w, set[i].1, place(here.row), x));
            assert(says_term(set[i].1.formal(), made[i].1));
            lemma_gives_there(w, made[i].1, place(here.row), here, x);
        }
        lemma_map_tells(w, p, at, values);
        if let Ok(before) = table(w, *q, at.part(0)) {
            if all_in_order(before) {
                let after = before.map_values(
                    |t: Tuple| Tuple { row: set_on(t.row, made, kept, drop, values(t.row)), ..t },
                );
                assert(table(w, p, at) == Ok::<Table, opentide_semantics::env::Stop>(after));
                let (was, out) = (rows_of(w.env, by, before), rows_of(w.env, into, after));
                assert forall|n: int| 0 <= n < before.len() implies in_order(
                    (#[trigger] after[n]).row,
                ) && rel(s, was[n].row, out[n]) by {
                    let row = before[n].row;
                    let pairs = Seq::new(made.len(), |i: int| (made[i].0, values(row)[i]));
                    let names = kept_names(keep);
                    lemma_staying_less(row, drop, drop);
                    match kept {
                        Some(naming) => {
                            lemma_staying_less(row, naming, drop);
                            assert(naming.names =~= names->0);
                            assert(naming.like =~= Seq::<Text>::empty());
                            assert(naming == (means::Naming {
                                names: names->0,
                                like: Seq::empty(),
                            }));
                            lemma_less_over(row, Seq::empty(), not_listed(naming));
                        },
                        None => {},
                    }
                    assert(after[n].row =~= over(base_of(row, names), pairs));
                    lemma_over_in_order(base_of(row, names), pairs);
                    assert forall|i: int| 0 <= i < pairs.len() implies (#[trigger] pairs[i]).0
                        == set[i].0@ && one(pairs[i].1) == (wants[i])(asked_at(row)) by {
                        assert(made[i].0 == set[i].0@);
                        let x = chosen(i, row);
                    }
                    assert(mapped_row(row, names, set, wants, asked_at(row), after[n].row));
                    assert(was[n].row == row);
                    assert(out[n] == (Row {
                        row: after[n].row,
                        place: place_of(w.env, into, after[n].row),
                    }));
                }
                assert(each_of(rel)(s, was, out));
            }
        }
    }
}

/// The names that a `map` keeps.
pub open spec fn kept_names(keep: Option<Seq<String>>) -> Option<Seq<Text>> {
    match keep {
        Some(names) => Some(names.map_values(|s: String| s@)),
        None => None,
    }
}

/// A `map` that sets these gives, of each row, one that `rel` holds of.
pub proof fn lemma_mapped(
    of: Lower<'_, '_>,
    k: Known,
    input: formal::Json,
    node: formal::Json,
    how: How,
    by: Seq<Named>,
    into: Seq<Named>,
    may: May,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    keep: Option<Seq<String>>,
    rel: spec_fn(Setting, Record, Row) -> bool,
)
    requires
        given(input, how, by, may),
        knows(*of.shown, k),
        lowers(of, how),
        wants.len() == set.len(),
        forall|i: int| 0 <= i < set.len() ==> is_set(of, (#[trigger] set[i]).1, wants[i]),
        match keep {
            Some(names) => is_node(
                node,
                "map"@,
                seq![("input"@, input), ("set"@, each_pair(set)), ("keep"@, each(names))],
            ),
            None => is_node(node, "map"@, seq![("input"@, input), ("set"@, each_pair(set))]),
        },
        forall|w: World, at: Scope, row: Record, after: Record|
            is_read(how, w, at) && in_order(row) && #[trigger] mapped_row(
                row,
                kept_names(keep),
                set,
                wants,
                asked(setting(how, w, at), k, row),
                after,
            ) ==> rel(
                setting(how, w, at),
                row,
                Row { row: after, place: place_of(w.env, into, after) },
            ),
    ensures
        given(node, how, into, then(may, each_of(rel))),
{
    let step = each_of(rel);
    assert forall|p: means::Plan, w: World, at: Scope|
        #![trigger says_plan(node, p), is_read(how, w, at)]
        says_plan(node, p) && is_read(how, w, at) implies exists|q: means::Plan, below: Scope|
        says_plan(input, q) && is_below(how, w, at, how, w, below) && #[trigger] steps(
            (p, w, at),
            (q, w, below),
            by,
            into,
            setting(how, w, at),
            step,
        ) by {
        lemma_part_is_below(how, w, at, 0);
        lemma_mapped_steps(of, k, input, node, how, by, into, set, wants, keep, rel, p, w, at);
    }
    lemma_given_step(input, node, how, by, into, may, step);
}

/// What the row of a `map` has: what each term wants under its name, and under another
/// name what the columns that it goes on with have.
pub proof fn lemma_row_has(
    row: Record,
    keep: Option<Seq<Text>>,
    set: Seq<(String, Term)>,
    wants: Seq<spec_fn(Asked) -> Value>,
    q: Asked,
    after: Record,
)
    requires
        in_order(row),
        mapped_row(row, keep, set, wants, q, after),
        forall|p: int, r: int|
            0 <= p < r < set.len() ==> (#[trigger] set[p]).0@ != (#[trigger] set[r]).0@,
    ensures
        in_order(after),
        forall|p: int|
            0 <= p < set.len() ==> results::has(after, (#[trigger] set[p]).0@, (wants[p])(q)),
        forall|name: Text| #[trigger]
            as_map(after).contains_key(name) ==> (exists|p: int|
                0 <= p < set.len() && (#[trigger] set[p]).0@ == name) || match keep {
                Some(names) => names.contains(name),
                None => true,
            },
        forall|name: Text|
            (forall|p: int| 0 <= p < set.len() ==> (#[trigger] set[p]).0@ != name) && (
            keep matches Some(names) ==> names.contains(name)) ==> #[trigger] results::same_at(
                after,
                row,
                name,
            ),
{
    let pairs = choose|pairs: Record|
        {
            &&& pairs.len() == set.len()
            &&& forall|p: int|
                0 <= p < pairs.len() ==> (#[trigger] pairs[p]).0 == set[p].0@ && one(pairs[p].1)
                    == (wants[p])(q)
            &&& after == #[trigger] over(base_of(row, keep), pairs)
        };
    let base = base_of(row, keep);
    match keep {
        Some(names) => {
            let gone = not_listed(means::Naming { names, like: Seq::empty() });
            lemma_less_over(row, Seq::empty(), gone);
            lemma_less_map(row, gone);
        },
        None => {},
    }
    assert forall|p: int, r: int| 0 <= p < r < pairs.len() implies (#[trigger] pairs[p]).0 != (
    #[trigger] pairs[r]).0 by {
        assert(pairs[p].0 == set[p].0@);
        assert(pairs[r].0 == set[r].0@);
    }
    lemma_each_set(pairs);
    lemma_over_map(base, pairs);
    lemma_over_in_order(base, pairs);
    assert forall|p: int| 0 <= p < set.len() implies results::has(
        after,
        (#[trigger] set[p]).0@,
        (wants[p])(q),
    ) by {
        assert(pairs[p].0 == set[p].0@);
        assert(as_map(pairs).contains_key(pairs[p].0));
        lemma_column_there(after, set[p].0@);
    }
    assert forall|name: Text| #[trigger] as_map(after).contains_key(name) implies (exists|p: int|
        0 <= p < set.len() && (#[trigger] set[p]).0@ == name) || match keep {
        Some(names) => names.contains(name),
        None => true,
    } by {
        if as_map(pairs).contains_key(name) {
            let p = choose|p: int| 0 <= p < pairs.len() && (#[trigger] pairs[p]).0 == name;
            assert(set[p].0@ == name);
        } else {
            assert(as_map(base).contains_key(name));
        }
    }
    assert forall|name: Text|
        (forall|p: int| 0 <= p < set.len() ==> (#[trigger] set[p]).0@ != name) && (
        keep matches Some(names) ==> names.contains(name)) implies #[trigger] results::same_at(
        after,
        row,
        name,
    ) by {
        if as_map(pairs).contains_key(name) {
            let p = choose|p: int| 0 <= p < pairs.len() && (#[trigger] pairs[p]).0 == name;
            assert(set[p].0@ == name);
        }
    }
}

/// A name with `$s` and a number is one of the module's own.
pub proof fn lemma_sort_hidden(n: nat)
    ensures
        results::hidden(seq!['$', 's'] + decimal(n)),
{
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    reveal_strlit("$before$time");
    reveal_strlit("$before$arrived");
    lemma_decimal(n);
    let name = seq!['$', 's'] + decimal(n);
    assert(name[0] == '$' && name[1] == 's');
    assert(name[2] == decimal(n)[0]);
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i');
    assert("$source"@[2] == 'o');
    assert("$before"@[1] == 'b' && "$before$time"@[1] == 'b' && "$before$arrived"@[1] == 'b');
}

// ---- The box of the columns without a name
/// A read of a column, as an argument of a box.
pub open spec fn is_column_read(of: Argument) -> bool {
    of matches Argument::Of(read) && plainly(read.formal()) && forall|x: means::Term| #[trigger]
        says_term(read.formal(), x) ==> x is Field
}

/// A name that begins with `$f` is one of the module's own.
pub proof fn lemma_starts_hidden(name: Text)
    requires
        meaning::starts(name, "$f"@),
    ensures
        results::hidden(name),
{
    reveal_strlit("$f");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    reveal_strlit("$before$time");
    reveal_strlit("$before$arrived");
    assert(name.take(2)[0] == name[0] && name.take(2)[1] == name[1]);
    assert(name[0] == '$' && name[1] == 'f');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    assert("$before"@[1] == 'b' && "$before$time"@[1] == 'b' && "$before$arrived"@[1] == 'b');
}

// ---- The columns that no page names
/// Some length is more than that of every name of a row.
proof fn lemma_longest(r: Record) -> (most: nat)
    ensures
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0.len() < most,
    decreases r.len(),
{
    if r.len() == 0 {
        0
    } else {
        let before = lemma_longest(r.drop_last());
        let last = r.last().0.len() + 1;
        let most = if before < last {
            last
        } else {
            before
        };
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).0.len() < most by {
            if i < r.len() - 1 {
                assert(r.drop_last()[i] == r[i]);
            }
        }
        most
    }
}

/// A row lacks some column that no query can name.
pub proof fn lemma_hidden_absent(r: Record)
    ensures
        exists|name: Text| #[trigger]
            results::hidden(name) && results::has(r, name, Value::Missing),
{
    let most = lemma_longest(r);
    let name = seq!['$'] + Seq::new(most + 20, |i: int| 'x');
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    assert(name[0] == '$' && name[1] == 'x');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    assert("$before"@[1] == 'b');
    if results::is_before(name) {
        assert(name.take(7)[1] == name[1]);
    }
    assert(results::hidden(name));
    assert(!name.contains('.')) by {
        assert forall|i: int| 0 <= i < name.len() implies name[i] != '.' by {}
    }
    if as_map(r).contains_key(name) {
        lemma_has_column(r, name);
    }
    lemma_plain_column(r, name);
    assert(results::has(r, name, Value::Missing));
}

/// The column that a box of column names sets is one that no query can name.
pub proof fn lemma_names_hidden()
    ensures
        results::hidden("$names"@),
{
    reveal_strlit("$");
    reveal_strlit("$names");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$id");
    reveal_strlit("$source");
    reveal_strlit("$before");
    let n = "$names"@;
    assert(n.take(1) =~= "$"@);
    assert(n[1] == 'n');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a' && "$id"@[1] == 'i' && "$source"@[1] == 's');
    if results::is_before(n) {
        assert(n.take(7).len() == 7);
    }
}

/// Whether two rows differ in no column but the one that a box of column names sets.
pub open spec fn same_but_names(a: Record, b: Record) -> bool {
    forall|name: Text| name != "$names"@ ==> #[trigger] results::same_at(a, b, name)
}

/// Whether these are the rows once such a box has been asked of them.
pub open spec fn renamed(e: Env, by: Seq<Named>, before: Seq<Row>, out: Seq<Row>) -> bool {
    &&& out.len() == before.len()
    &&& forall|i: int|
        0 <= i < before.len() ==> {
            &&& same_but_names(before[i].row, (#[trigger] out[i]).row)
            &&& before[i].place == place_of(e, by, before[i].row)
            &&& out[i].place == place_of(e, by, out[i].row)
            &&& in_order(out[i].row)
        }
}

/// The step that such a box does to the rows of a plan.
pub open spec fn renaming(by: Seq<Named>) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| renamed(s.env, by, before, out)
}

/// A plan with no such box has rows that are so of its own.
pub proof fn lemma_given_unrenamed(j: formal::Json, how: How, by: Seq<Named>, may: May)
    requires
        given(j, how, by, may),
    ensures
        given(j, how, by, then(may, renaming(by))),
{
    let wider = then(may, renaming(by));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(j, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        wider,
    ) by {
        assert(gives_so(p, how, w, at, by, may));
        let rows = rows_of(w.env, by, table(w, p, at)->Ok_0);
        let s = setting(how, w, at);
        assert(s.env == w.env);
        let t = table(w, p, at)->Ok_0;
        assert(all_in_order(t));
        assert forall|i: int| 0 <= i < rows.len() implies in_order((#[trigger] rows[i]).row) by {
            assert(in_order(t[i].row));
        }
        assert(renamed(s.env, by, rows, rows));
        assert(may(s, rows) && renaming(by)(s, rows, rows));
    }
}

/// A box of one input has its inputs, its rows and what it sets under those names.
pub proof fn lemma_members_said(
    of: Boxed,
    inputs: formal::Json,
    rows: formal::Json,
    sets: formal::Json,
    node: formal::Json,
)
    requires
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows)) + seq![("sets"@, sets)],
        ),
    ensures
        opentide_semantics::canonical::get(node, "inputs"@) == Some(inputs),
        opentide_semantics::canonical::get(node, "rows"@) == Some(rows),
        opentide_semantics::canonical::get(node, "sets"@) == Some(sets),
{
    reveal_strlit("node");
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_strlit("inputs");
    reveal_strlit("rows");
    reveal_strlit("sets");
    let members = of.says().insert(1, ("inputs"@, inputs)).push(("rows"@, rows)) + seq![
        ("sets"@, sets),
    ];
    let all = seq![("node"@, formal::Json::Str("box"@))] + members;
    let n = all.len() as int;
    assert(of.says().len() >= 3 && of.says().len() <= 6);
    assert(all[2] == ("inputs"@, inputs));
    assert(all[n - 2] == ("rows"@, rows));
    assert(all[n - 1] == ("sets"@, sets));
    assert forall|m: int| 2 < m < n implies (#[trigger] all[m]).0 != "inputs"@ by {
        if m < n - 2 {
            assert(all[m] == of.says()[m - 2]);
        }
    }
    lemma_there(all, 2);
    lemma_there(all, n - 2);
    lemma_there(all, n - 1);
}

/// What a record has under a name, one of its columns has that name.
proof fn lemma_has_column(r: Record, name: Text)
    requires
        as_map(r).contains_key(name),
    ensures
        exists|i: int| 0 <= i < r.len() && (#[trigger] r[i]).0 == name,
    decreases r.len(),
{
    if r.last().0 != name {
        lemma_has_column(r.drop_last(), name);
        let i = choose|i: int|
            0 <= i < r.drop_last().len() && (#[trigger] r.drop_last()[i]).0 == name;
        assert(r[i] == r.drop_last()[i]);
    } else {
        assert(r[r.len() - 1].0 == name);
    }
}

/// A row that a box of names answers for differs from the one it was asked of in that
/// column alone.
proof fn lemma_answer_renames(row: Record, v: Value)
    requires
        in_order(row),
    ensures
        same_but_names(row, over(row, added(v, Some(seq!["$names"@])))),
        in_order(over(row, added(v, Some(seq!["$names"@])))),
{
    let names = seq!["$names"@];
    let set = added(v, Some(names));
    lemma_over_map(row, set);
    lemma_over_in_order(row, set);
    assert forall|name: Text| name != "$names"@ implies #[trigger] results::same_at(
        row,
        over(row, set),
        name,
    ) by {
        if as_map(set).contains_key(name) {
            lemma_has_column(set, name);
            let i = choose|i: int| 0 <= i < set.len() && (#[trigger] set[i]).0 == name;
            if let Value::Map(r) = one(v) {
                let listed = |c: (Text, Value)| names.contains(c.0);
                assert(set == r.filter(listed));
                r.lemma_filter_pred(listed, i);
                assert(names.contains(set[i].0));
            }
        }
    }
}

/// Rows of which each is answered with one are as many.
proof fn lemma_each_one(n: nat, f: spec_fn(int) -> Fate<Table>)
    requires
        forall|i: int| 0 <= i < n ==> ((#[trigger] f(i)) matches Ok(t) && t.len() == 1),
    ensures
        each_row(n, f) matches Ok(t) && t.len() == n && forall|i: int|
            0 <= i < n ==> #[trigger] t[i] == f(i)->Ok_0[0],
    decreases n,
{
    if n > 0 {
        lemma_each_one((n - 1) as nat, f);
        let done = each_row((n - 1) as nat, f)->Ok_0;
        assert(f(n - 1) is Ok);
        let more = f(n - 1)->Ok_0;
        let all = done + more;
        assert(each_row(n, f) == Ok::<Table, Stop>(all));
        assert forall|i: int| 0 <= i < n implies #[trigger] all[i] == f(i)->Ok_0[0] by {
            if i < done.len() {
                assert(all[i] == done[i]);
            } else {
                assert(all[i] == more[0]);
            }
        }
    }
}

/// What a box of names answers: each row that it was asked of, but for that column.
proof fn lemma_names_answered(
    w: World,
    of: Boxed,
    call: means::Opaque,
    inputs: Seq<Table>,
    at: Scope,
)
    requires
        never_stops(of),
        of.on_failure == Some(OnFailure::Missing),
        crate::made::box_says(of, call),
        inputs.len() == 1,
        all_in_order(inputs[0]),
    ensures
        answered(w, call, inputs, BoxRows::Each, Some(seq!["$names"@]), at) matches Ok(t)
            && all_in_order(t) && t.len() == inputs[0].len() && forall|i: int|
            0 <= i < t.len() ==> same_but_names(inputs[0][i].row, (#[trigger] t[i]).row),
{
    reveal(opentide_semantics::meaning::answered);
    reveal(opentide_semantics::meaning::reply);
    reveal(opentide_semantics::meaning::said_of_one);
    let names = Some(seq!["$names"@]);
    let f = |i: int|
        {
            let t = inputs[0][i];
            let here = at.on(i as nat, t.row);
            match arguments(w, call.args, here) {
                Err(stop) => Err(stop),
                Ok(args) => said_of_one(
                    reply(w.env, Ask { call, args, inputs, site: here.site }),
                    false,
                    names,
                    t,
                ),
            }
        };
    assert forall|i: int| 0 <= i < inputs[0].len() implies ((#[trigger] f(i)) matches Ok(t)
        && t.len() == 1 && same_but_names(inputs[0][i].row, t[0].row) && in_order(t[0].row)) by {
        let t = inputs[0][i];
        let here = at.on(i as nat, t.row);
        lemma_box_reads(w, of, call, here);
        let args = arguments(w, call.args, here)->Ok_0;
        let ask = Ask { call, args, inputs, site: here.site };
        assert(in_order(inputs[0][i].row));
        match (w.env.boxes)(ask) {
            Reply::Gives(v) => {
                lemma_answer_renames(t.row, v);
            },
            Reply::Fails(_) => {
                assert(same_but_names(t.row, t.row));
            },
        }
    }
    lemma_each_one(inputs[0].len(), f);
    assert(answered(w, call, inputs, BoxRows::Each, names, at) == each_row(inputs[0].len(), f));
    let all = each_row(inputs[0].len(), f)->Ok_0;
    assert forall|i: int| 0 <= i < all.len() implies same_but_names(
        inputs[0][i].row,
        (#[trigger] all[i]).row,
    ) && in_order(all[i].row) by {
        assert(f(i) is Ok);
        assert(all[i] == f(i)->Ok_0[0]);
    }
}

/// A box of names over a plan gives the rows of the plan, but for that column.
pub proof fn lemma_boxed_names(
    of: Boxed,
    cols: Seq<String>,
    input: formal::Json,
    node: formal::Json,
    how: How,
    by: Seq<Named>,
    may: May,
)
    requires
        given(input, how, by, may),
        of.on_failure == Some(OnFailure::Missing),
        forall|p: int| 0 <= p < of.args@.len() ==> is_column_read(#[trigger] of.args@[p]),
        cols.len() == 1,
        cols[0]@ == "$names"@,
        is_node(
            node,
            "box"@,
            of.says().insert(1, ("inputs"@, formal::Json::List(seq![input]))).push(
                ("rows"@, BoxRows::Each.formal()),
            ) + seq![("sets"@, each(cols))],
        ),
    ensures
        given(node, how, by, then(may, renaming(by))),
{
    let listed = formal::Json::List(seq![input]);
    let rows = BoxRows::Each.formal();
    let sets = each(cols);
    let wider = then(may, renaming(by));
    reveal_strlit("$names");
    assert forall|i: int| 0 <= i < of.args@.len() implies reads_plainly(#[trigger] of.args@[i]) by {
        assert(is_column_read(of.args@[i]));
    }
    assert(never_stops(of));
    BoxRows::Each.lemma_reads();
    assert(formal::Json::Str(cols[0]@) == cols[0].formal());
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        by,
        wider,
    ) by {
        lemma_box_says(of, listed, rows, Some(sets), node, p);
        lemma_members_said(of, listed, rows, sets, node);
        assert(p->Opaque_rows == BoxRows::Each);
        assert(opentide_semantics::form::names(sets) =~= Some(seq!["$names"@])) by {
            let read = |v: formal::Json| opentide_semantics::form::a_name(v);
            let parts = cols.map_values(|c: String| c.formal());
            assert(sets == formal::Json::List(parts));
            assert(parts[0] == formal::Json::Str("$names"@));
            assert(forall|i: int| 0 <= i < parts.len() ==> read(#[trigger] parts[i]) is Some);
            assert(parts.map_values(|v: formal::Json| read(v)->0) =~= seq!["$names"@]);
        }
        assert(p->Opaque_sets == Some(seq!["$names"@]));
        let call = p->Opaque_call;
        let inputs = p->Opaque_inputs;
        let below = at.part(0);
        let q = inputs[0];
        assert(says_plan(seq![input][0], inputs[0]));
        lemma_part_is_below(how, w, at, 0);
        assert(gives_so(q, how, w, below, by, may));
        let found = seq![table(w, q, below)->Ok_0];
        lemma_one_input(w, inputs, at, found[0]);
        box_is(w, p, at);
        lemma_names_answered(w, of, call, found, at.part(9));
        let t = table(w, p, at)->Ok_0;
        let before = rows_of(w.env, by, found[0]);
        let out = rows_of(w.env, by, t);
        let s = setting(how, w, at);
        assert(s.env == w.env);
        assert(may(setting(how, w, below), before));
        assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
            assert(in_order(t[i].row));
        }
        assert(renamed(s.env, by, before, out));
        assert(may(s, before) && renaming(by)(s, before, out));
    }
}

} // verus!
