//! What the `keep` of a `FOREACH` with a limit gives: the first rows of each value,
//! or of all.
//!
//! Only ghost code: a normal build has none of it.
use super::each_told::{
    each_at, each_name, lemma_flat_in, lemma_one_key, lemma_one_way, member_of, values_of,
};
use super::given::{How, May, all_in_order, given, gives_so, is_read, rows_of, setting, then};
use super::results::{self, Row, Setting};
use crate::form::Value as _;
use crate::made::nodes::{is_node, lemma_count, lemma_keep_says, lemma_set, says_order};
use crate::made::{lemma_absent, lemma_there, says_plan, says_term};
use crate::told::fields::lemma_open_term_taken;
use crate::told::groups::{
    in_a_group, is_grouped, is_some_of, keys_by, keys_in, lemma_keep_each_tells, rises,
};
use crate::told::rows::within;
use crate::told::{gives, lemma_plain_gives, second};
use crate::words::{KeepTies, ListKey, MissingKey, PastKeep};
use opentide_semantics::env::{Env, Scope, Table, Tuple};
use opentide_semantics::keys::{Group, as_keys, choices, different_keys, those};
use opentide_semantics::meaning::{World, table};
use opentide_semantics::value::{
    Record, Text, Value, column, in_order, key, lemma_one_is_settled, one,
};
use opentide_semantics::{json as formal, module as means};
use vstd::prelude::*;
use vstd::set_lib::{lemma_int_range, set_int_range};

verus! {

// ---- The first of them
/// Whether these numbers are the rows by the value that they have: each in the group
/// of its value and in no other.
pub open spec fn is_parted(rows: Seq<Row>, groups: Seq<Seq<int>>) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g]).len() > 0 && groups[g].no_duplicates()
    &&& forall|g: int, i: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g].contains(i) <==> 0 <= i < rows.len() && key(
            each_at(rows[i].row),
        ) == key(each_at(rows[groups[g][0]].row)))
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> key(each_at(rows[(#[trigger] groups[g])[0]].row)) != key(
            each_at(rows[(#[trigger] groups[h])[0]].row),
        )
    &&& forall|i: int| 0 <= i < rows.len() ==> #[trigger] in_some(groups, i)
}

/// Whether one of the groups has this number.
pub open spec fn in_some(groups: Seq<Seq<int>>, i: int) -> bool {
    exists|g: int| 0 <= g < groups.len() && (#[trigger] groups[g]).contains(i)
}

/// The number of every row of so many.
pub open spec fn every_number(n: nat) -> Seq<int> {
    Seq::new(n, |i: int| i)
}

/// Whether these are the first rows: as many as `most` of each value's, or of all.
pub open spec fn is_first_each(e: Env, most: nat, before: Seq<Row>, out: Seq<Row>) -> bool {
    if results::picks_second(e, "foreach_limit"@) {
        exists|groups: Seq<Seq<int>>, picked: Seq<Seq<int>>|
            #![trigger is_parted(before, groups), picked.len()]
            {
                &&& is_parted(before, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g], most)
                &&& out == picked.flatten().map_values(|i: int| before[i])
            }
    } else {
        exists|picked: Seq<int>| #[trigger]
            is_some_of(picked, every_number(before.len()), most) && out == picked.map_values(
                |i: int| before[i],
            )
    }
}

/// The step that keeps the first of them.
pub open spec fn keeping(most: nat) -> spec_fn(Setting, Seq<Row>, Seq<Row>) -> bool {
    |s: Setting, before: Seq<Row>, out: Seq<Row>| is_first_each(s.env, most, before, out)
}

/// The members of the `keep` of a `FOREACH` with a limit.
pub open spec fn keep_members(input: formal::Json, most: u32, per: formal::Json) -> Seq<
    (Text, formal::Json),
> {
    seq![
        ("input"@, input),
        ("n"@, formal::Json::Int(most as int)),
        ("per"@, formal::Json::List(seq![per])),
        ("missing_key"@, MissingKey::Same.formal()),
        ("order"@, formal::Json::List(Seq::empty())),
        ("past"@, PastKeep::Cut.formal()),
        ("ties"@, KeepTies::Pick.formal()),
    ]
}

/// Whether a term is the one that the `keep` takes the rows by: the value, or one word
/// for all.
pub open spec fn takes_each(per: formal::Json) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(per, x) ==> (x matches means::Term::Open(open) && open.id
            == super::meaning::open_name("foreach_limit"@) && (open.candidates matches Some(of)
            && of.len() == 2 && of[0] == means::Term::Const(Value::Str("all"@)) && of[1]
            == means::Term::Field(each_name(), None)))
}

/// What that `keep` is read as.
proof fn lemma_keep_names(
    input: formal::Json,
    most: u32,
    per: formal::Json,
    j: formal::Json,
    p: means::Plan,
)
    requires
        says_plan(j, p),
        is_node(j, "keep"@, keep_members(input, most, per)),
    ensures
        p matches means::Plan::Keep { input: q, n, per: by, order, ties, past } && says_plan(
            input,
            *q,
        ) && n == means::Choice::Set(most as nat) && by.terms.len() == 1 && says_term(
            per,
            by.terms[0],
        ) && by.missing == Some(means::Choice::Set(MissingKey::Same)) && by.list
            == means::Choice::Set(ListKey::Whole) && order == means::Choice::Set(
            Seq::<means::OrderKey>::empty(),
        ) && ties == means::Choice::Set(KeepTies::Pick) && past == means::Choice::Set(
            PastKeep::Cut,
        ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("n");
    reveal_strlit("per");
    reveal_strlit("missing_key");
    reveal_strlit("list_key");
    reveal_strlit("order");
    reveal_strlit("past");
    reveal_strlit("ties");
    reveal_strlit("keep");
    reveal_strlit("open");
    assert("node"@ != "past"@ && "node"@ != "ties"@ && "past"@ != "ties"@) by {
        assert("node"@[0] != "past"@[0]);
        assert("node"@[0] != "ties"@[0]);
        assert("past"@[0] != "ties"@[0]);
    }
    assert("input"@ != "order"@) by {
        assert("input"@[0] != "order"@[0]);
    }
    let all = seq![("node"@, formal::Json::Str("keep"@))] + keep_members(input, most, per);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    lemma_there(all, 3);
    lemma_there(all, 4);
    lemma_there(all, 5);
    lemma_there(all, 6);
    lemma_there(all, 7);
    lemma_absent(all);
    assert(member_of(j, "node"@, all));
    assert(member_of(j, "input"@, all));
    assert(member_of(j, "n"@, all));
    assert(member_of(j, "per"@, all));
    assert(member_of(j, "missing_key"@, all));
    assert(member_of(j, "list_key"@, all));
    assert(member_of(j, "order"@, all));
    assert(member_of(j, "past"@, all));
    assert(member_of(j, "ties"@, all));
    lemma_keep_says(j, p);
    if let means::Plan::Keep { n, per: by, order, ties, past, .. } = p {
        lemma_count(most, n);
        assert(most.formal() == formal::Json::Int(most as int));
        lemma_set::<MissingKey>(MissingKey::Same, by.missing->0);
        lemma_set::<PastKeep>(PastKeep::Cut, past);
        lemma_set::<KeepTies>(KeepTies::Pick, ties);
        let empty = formal::Json::List(Seq::empty());
        reveal(says_order);
        let deep = choose|deep: nat| #[trigger]
            opentide_semantics::form::order(opentide_semantics::form::readers(deep), empty) == Some(
                order,
            );
        reveal(opentide_semantics::form::order);
        assert(!opentide_semantics::canonical::has_key(empty, "open"@));
        assert(order->Set_0 =~= Seq::<means::OrderKey>::empty());
        assert(seq![per][0] == per);
    }
}

/// A row by one column that is one value has one key.
proof fn lemma_single_key(x: Value)
    ensures
        keys_in(MissingKey::Same, ListKey::Whole, seq![x]) == seq![seq![one(x)]],
{
    let columns = seq![x].map_values(|v: Value| choices(v, ListKey::Whole));
    let of = seq![one(x)];
    assert(choices(x, ListKey::Whole) =~= of);
    assert(columns =~= seq![of]);
    lemma_one_way(of);
    let ways = seq![of];
    assert(of.map_values(|v: Value| seq![v]) =~= ways);
    assert(ways.drop_last() =~= Seq::<Seq<Value>>::empty());
    reveal_with_fuel(different_keys, 2);
    assert(different_keys(ways) =~= ways);
}

/// Whether these groups are rows by these values: the rows of each value together, and
/// no two groups for one.
pub open spec fn by_value(of: Seq<Value>, groups: Seq<Group>) -> bool {
    &&& forall|g: int|
        0 <= g < groups.len() ==> {
            &&& (#[trigger] groups[g]).rows.len() > 0
            &&& groups[g].rows.no_duplicates()
            &&& 0 <= groups[g].rows[0] < of.len()
            &&& groups[g].values == seq![of[groups[g].rows[0]]]
        }
    &&& forall|g: int, i: int|
        0 <= g < groups.len() ==> (#[trigger] groups[g].rows.contains(i) <==> 0 <= i < of.len()
            && key(of[i]) == key(groups[g].values[0]))
    &&& forall|i: int|
        #![trigger of[i]]
        0 <= i < of.len() ==> exists|g: int|
            0 <= g < groups.len() && key(of[i]) == key((#[trigger] groups[g]).values[0])
    &&& forall|g: int, h: int|
        0 <= g < h < groups.len() ==> key((#[trigger] groups[g]).values[0]) != key(
            (#[trigger] groups[h]).values[0],
        )
}

/// The groups of rows by one value each are by those values.
proof fn lemma_grouped_by_value(
    rows: Table,
    by_keys: spec_fn(Record) -> Seq<Seq<Value>>,
    of: Seq<Value>,
    groups: Seq<Group>,
)
    requires
        is_grouped(rows, by_keys, groups),
        of.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] by_keys(rows[i].row) == seq![seq![of[i]]],
    ensures
        by_value(of, groups),
{
    assert forall|g: int| 0 <= g < groups.len() implies {
        &&& (#[trigger] groups[g]).rows.len() > 0
        &&& groups[g].rows.no_duplicates()
        &&& 0 <= groups[g].rows[0] < of.len()
        &&& groups[g].values == seq![of[groups[g].rows[0]]]
    } by {
        lemma_group_value(rows, by_keys, of, groups, g);
    }
    assert forall|g: int, i: int| 0 <= g < groups.len() implies (#[trigger] groups[g].rows.contains(
        i,
    ) <==> 0 <= i < of.len() && key(of[i]) == key(groups[g].values[0])) by {
        lemma_group_value(rows, by_keys, of, groups, g);
        if 0 <= i < rows.len() {
            lemma_has_own_key(by_keys(rows[i].row), of[i], groups[g].values[0]);
            assert(groups[g].values =~= seq![groups[g].values[0]]);
        }
    }
    assert forall|i: int| #![trigger of[i]] 0 <= i < of.len() implies exists|g: int|
        0 <= g < groups.len() && key(of[i]) == key((#[trigger] groups[g]).values[0]) by {
        let v = of[i];
        assert(by_keys(rows[i].row)[0] == seq![v]);
        assert(in_a_group(groups, by_keys(rows[i].row)[0]));
        let g = choose|g: int|
            0 <= g < groups.len() && as_keys((#[trigger] groups[g]).values) == as_keys(seq![v]);
        lemma_group_value(rows, by_keys, of, groups, g);
        assert(groups[g].values =~= seq![groups[g].values[0]]);
        lemma_one_key(groups[g].values[0], v);
    }
    assert forall|g: int, h: int| 0 <= g < h < groups.len() implies key(
        (#[trigger] groups[g]).values[0],
    ) != key((#[trigger] groups[h]).values[0]) by {
        lemma_group_value(rows, by_keys, of, groups, g);
        lemma_group_value(rows, by_keys, of, groups, h);
        assert(as_keys(groups[g].values) != as_keys(groups[h].values));
        assert(groups[g].values =~= seq![groups[g].values[0]]);
        assert(groups[h].values =~= seq![groups[h].values[0]]);
        lemma_one_key(groups[g].values[0], groups[h].values[0]);
    }
}

/// A group has rows, each once, and the value of its first.
proof fn lemma_group_value(
    rows: Table,
    by_keys: spec_fn(Record) -> Seq<Seq<Value>>,
    of: Seq<Value>,
    groups: Seq<Group>,
    g: int,
)
    requires
        is_grouped(rows, by_keys, groups),
        of.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> #[trigger] by_keys(rows[i].row) == seq![seq![of[i]]],
        0 <= g < groups.len(),
    ensures
        groups[g].rows.len() > 0,
        groups[g].rows.no_duplicates(),
        0 <= groups[g].rows[0] < rows.len(),
        groups[g].values == seq![of[groups[g].rows[0]]],
{
    let group = groups[g];
    assert(group.rows.len() > 0);
    assert(rises(group.rows));
    assert(group.rows.no_duplicates()) by {
        assert forall|a: int, b: int|
            0 <= a < group.rows.len() && 0 <= b < group.rows.len() && a != b implies group.rows[a]
            != group.rows[b] by {
            if a < b {
                assert(group.rows[a] < group.rows[b]);
            } else {
                assert(group.rows[b] < group.rows[a]);
            }
        }
    }
    let first = group.rows[0];
    assert(group.rows.contains(first));
    assert(by_keys(rows[first].row).contains(group.values));
}

/// A row with one key has the key of a value where its own value is that one.
proof fn lemma_has_own_key(found: Seq<Seq<Value>>, v: Value, other: Value)
    requires
        found == seq![seq![v]],
    ensures
        crate::told::groups::has_key(found, seq![other]) <==> key(v) == key(other),
{
    lemma_one_key(v, other);
    if crate::told::groups::has_key(found, seq![other]) {
        let j = choose|j: int|
            0 <= j < found.len() && as_keys(#[trigger] found[j]) == as_keys(seq![other]);
        assert(found[j] == seq![v]);
    }
    if key(v) == key(other) {
        assert(as_keys(found[0]) == as_keys(seq![other]));
    }
}

/// Groups by the values that rows have part the rows by them.
proof fn lemma_parted(before: Seq<Row>, of: Seq<Value>, groups: Seq<Group>)
    requires
        of == values_of(before),
        by_value(of, groups),
    ensures
        is_parted(before, groups.map_values(|g: Group| g.rows)),
{
    let parted = groups.map_values(|g: Group| g.rows);
    assert forall|g: int| 0 <= g < parted.len() implies (#[trigger] parted[g]).len() > 0
        && parted[g].no_duplicates() by {
        assert(groups[g].rows.len() > 0);
    }
    assert forall|g: int, i: int| 0 <= g < parted.len() implies (#[trigger] parted[g].contains(i)
        <==> 0 <= i < before.len() && key(each_at(before[i].row)) == key(
        each_at(before[parted[g][0]].row),
    )) by {
        lemma_parted_group(before, of, groups, g);
        assert(parted[g] == groups[g].rows);
        assert(groups[g].rows.contains(i) <==> 0 <= i < of.len() && key(of[i]) == key(
            groups[g].values[0],
        ));
        if 0 <= i < before.len() {
            assert(of[i] == each_at(before[i].row));
        }
    }
    assert forall|g: int, h: int| 0 <= g < h < parted.len() implies key(
        each_at(before[(#[trigger] parted[g])[0]].row),
    ) != key(each_at(before[(#[trigger] parted[h])[0]].row)) by {
        lemma_parted_group(before, of, groups, g);
        lemma_parted_group(before, of, groups, h);
        assert(parted[g] == groups[g].rows && parted[h] == groups[h].rows);
        assert(key(groups[g].values[0]) != key(groups[h].values[0]));
    }
    assert forall|i: int| 0 <= i < before.len() implies #[trigger] in_some(parted, i) by {
        assert(of[i] == each_at(before[i].row));
        let g = choose|g: int|
            0 <= g < groups.len() && key(of[i]) == key((#[trigger] groups[g]).values[0]);
        assert(groups[g].rows.contains(i));
        assert(parted[g] == groups[g].rows);
    }
}

/// The value of a group is that of its first row.
proof fn lemma_parted_group(before: Seq<Row>, of: Seq<Value>, groups: Seq<Group>, g: int)
    requires
        of == values_of(before),
        by_value(of, groups),
        0 <= g < groups.len(),
    ensures
        groups[g].values[0] == each_at(before[groups[g].rows[0]].row),
{
    assert(groups[g].rows.len() > 0);
}

/// Where all rows have one value, what is picked of the groups is as many as `most` of
/// all rows.
proof fn lemma_one_group(of: Seq<Value>, groups: Seq<Group>, picked: Seq<Seq<int>>, most: nat)
    requires
        by_value(of, groups),
        forall|i: int| 0 <= i < of.len() ==> #[trigger] of[i] == Value::Str("all"@),
        picked.len() == groups.len(),
        forall|g: int|
            0 <= g < groups.len() ==> is_some_of(#[trigger] picked[g], groups[g].rows, most),
    ensures
        is_some_of(picked.flatten(), every_number(of.len()), most),
{
    let all = every_number(of.len());
    let flat = picked.flatten();
    if of.len() == 0 {
        if groups.len() > 0 {
            assert(0 <= groups[0].rows[0] < of.len());
        }
        assert(picked =~= Seq::<Seq<int>>::empty());
        assert(flat =~= Seq::<int>::empty());
    } else {
        let v = of[0];
        let at = choose|g: int|
            0 <= g < groups.len() && key(of[0]) == key((#[trigger] groups[g]).values[0]);
        if groups.len() > 1 {
            let (a, b) = (groups[0], groups[1]);
            assert(a.values == seq![of[a.rows[0]]]);
            assert(b.values == seq![of[b.rows[0]]]);
            assert(key(a.values[0]) != key(b.values[0]));
        }
        assert(groups.len() == 1);
        let members = groups[0].rows;
        assert(groups[0].values == seq![of[members[0]]]);
        assert forall|i: int| #[trigger] members.contains(i) <==> 0 <= i < of.len() by {
            assert(groups[0].rows.contains(i) <==> 0 <= i < of.len() && key(of[i]) == key(
                groups[0].values[0],
            ));
        }
        members.unique_seq_to_set();
        lemma_int_range(0, of.len() as int);
        assert(members.to_set() =~= set_int_range(0, of.len() as int));
        assert(members.len() == all.len());
        picked.lemma_flatten_one_element();
        assert(picked =~= seq![picked[0]]);
        assert(flat =~= picked[0]);
        assert(is_some_of(picked[0], members, most));
        assert forall|i: int| 0 <= i < picked[0].len() implies all.contains(
            #[trigger] picked[0][i],
        ) by {
            assert(members.contains(picked[0][i]));
            assert(all[picked[0][i]] == picked[0][i]);
        }
    }
}

/// The `keep` of a `FOREACH` with a limit keeps the first rows of each value, or of
/// all.
pub proof fn lemma_picked(
    input: formal::Json,
    node: formal::Json,
    per: formal::Json,
    how: How,
    may: May,
    most: u32,
)
    requires
        given(input, how, Seq::empty(), may),
        is_node(node, "keep"@, keep_members(input, most, per)),
        takes_each(per),
    ensures
        given(node, how, Seq::empty(), then(may, keeping(most as nat))),
{
    let after = then(may, keeping(most as nat));
    assert forall|p: means::Plan, w: World, at: Scope|
        says_plan(node, p) && is_read(how, w, at) implies #[trigger] gives_so(
        p,
        how,
        w,
        at,
        Seq::empty(),
        after,
    ) by {
        lemma_keep_names(input, most, per, node, p);
        let q = *p->Keep_input;
        let by = p->Keep_per;
        assert(is_read(how, w, at.part(0)));
        assert(gives_so(q, how, w, at.part(0), Seq::empty(), may));
        let rows = table(w, q, at.part(0))->Ok_0;
        let s = setting(how, w, at);
        assert(setting(how, w, at.part(0)) == s);
        let before = rows_of(w.env, Seq::empty(), rows);
        assert(may(s, before));
        let per_value = results::picks_second(w.env, "foreach_limit"@);
        let value = |row: Record|
            if per_value {
                each_at(row)
            } else {
                Value::Str("all"@)
            };
        let values = |row: Record| seq![value(row)];
        assert forall|here: Scope, i: int|
            within(here, at) && 0 <= i < by.terms.len() implies #[trigger] gives(
            w,
            by.terms[i],
            here,
            values(here.row)[i],
        ) by {
            let x = by.terms[0];
            assert(says_term(per, x));
            let open = x->Open_0;
            let of = open.candidates->0;
            if per_value {
                lemma_plain_gives(w, of[1], here, each_at(here.row));
            } else {
                lemma_plain_gives(w, of[0], here, Value::Str("all"@));
            }
            assert(second(w.env, open.id) == per_value);
            lemma_open_term_taken(w, open, here, value(here.row));
        }
        lemma_keep_each_tells(w, p, at, values);
        let out = table(w, p, at)->Ok_0;
        let by_keys = keys_by(w.env, by, values);
        let (groups, picked) = choose|groups: Seq<Group>, picked: Seq<Seq<int>>|
            #![trigger groups.len(), picked.len()]
            {
                &&& is_grouped(rows, by_keys, groups)
                &&& picked.len() == groups.len()
                &&& forall|g: int|
                    0 <= g < groups.len() ==> is_some_of(
                        #[trigger] picked[g],
                        groups[g].rows,
                        most as nat,
                    )
                &&& out == those(rows, picked.flatten())
            };
        assert forall|i: int| 0 <= i < rows.len() implies #[trigger] by_keys(rows[i].row) == seq![
            seq![value(rows[i].row)],
        ] by {
            lemma_single_key(value(rows[i].row));
            lemma_one_is_settled(column(Value::Map(rows[i].row), each_name()));
            assert(one(Value::Str("all"@)) == Value::Str("all"@));
        }
        let of = rows.map_values(|t: Tuple| value(t.row));
        lemma_grouped_by_value(rows, by_keys, of, groups);
        let made = rows_of(w.env, Seq::empty(), out);
        let flat = picked.flatten();
        assert forall|i: int| 0 <= i < flat.len() implies 0 <= #[trigger] flat[i] < rows.len() by {
            let (g, j) = lemma_flat_in(picked, i);
            assert(is_some_of(picked[g], groups[g].rows, most as nat));
            assert(groups[g].rows.contains(picked[g][j]));
        }
        assert(made =~= flat.map_values(|i: int| before[i]));
        assert forall|i: int| 0 <= i < out.len() implies in_order((#[trigger] out[i]).row) by {
            assert(out[i] == rows[flat[i]]);
            assert(in_order(rows[flat[i]].row));
        }
        assert(all_in_order(out));
        if per_value {
            assert(of =~= values_of(before));
            lemma_parted(before, of, groups);
            let parted = groups.map_values(|g: Group| g.rows);
            assert forall|g: int| 0 <= g < parted.len() implies is_some_of(
                #[trigger] picked[g],
                parted[g],
                most as nat,
            ) by {
                assert(parted[g] == groups[g].rows);
            }
            assert(is_first_each(w.env, most as nat, before, made));
        } else {
            lemma_one_group(of, groups, picked, most as nat);
            assert(is_some_of(flat, every_number(before.len()), most as nat));
            assert(is_first_each(w.env, most as nat, before, made));
        }
        assert(keeping(most as nat)(s, before, made));
        assert(after(s, made));
    }
}

} // verus!
