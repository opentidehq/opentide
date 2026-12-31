//! The row of a lookup file that some values find.
//!
//! What is proved: a plan that takes the values as parameters gives one row, whatever it finds,
//! with each column that is asked for as a list ([`finds`]): of what the one row of the file has
//! there whose key columns have these values as their texts, and empty where there is no such row
//! or its cell is empty.
//!
//! What is taken for granted: the file holds texts ([`files_hold_texts`]), and the values find one
//! row at most. Several come in the order of the file, which a table of a module has not.
#[cfg(verus_keep_ghost)]
use opentide_core::duration::{decimal_text, digit_char};
#[cfg(verus_keep_ghost)]
use opentide_semantics::aggregate::{aggregate, aggregated, own_scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop, Table as Tuples, Tuple, as_map, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::equation::reference_is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::present;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, table as gives_table};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes::{merged, stored, unbacked};
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, holds, lemma_one_is_settled, listed, one, over, value_at,
};
use vstd::prelude::*;

use opentide_core::duration::decimal_of;

#[cfg(verus_keep_ghost)]
use super::cells::{cell, is_plain_row};
use super::filed::full_cell;
#[cfg(verus_keep_ghost)]
use super::filed::{
    files_hold_texts, full, held_at, is_text_row, is_texty, lemma_filters_beside, lemma_text_cells,
};
#[cfg(verus_keep_ghost)]
use super::held::is_flat;
#[cfg(verus_keep_ghost)]
use super::meaning::column_of;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::joined::is_file;
use super::table::own;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Agg, Aggregate, Keys, Op, Plan, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::{
    aggregate_json, is_node, lemma_aggregate_says, lemma_group_says, lemma_reference_says,
    lemma_set, says_aggregate,
};
#[cfg(verus_keep_ghost)]
use crate::made::{each, each_says, lemma_absent, lemma_there, says, says_plan, says_term};
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::applied::{lemma_key_at, lemma_keys, lemma_over_in_order, lemma_over_map};
#[cfg(verus_keep_ghost)]
use crate::told::fields::lemma_param_gives;
#[cfg(verus_keep_ghost)]
use crate::told::folded::{
    every, group_at, group_own, lemma_exact_of_values, lemma_one_row, read_in, row_said,
};
#[cfg(verus_keep_ghost)]
use crate::told::plans::lemma_node;
#[cfg(verus_keep_ghost)]
use crate::told::rows::{lemma_filter_on, within};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_all_tells, tells, true_when, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{As, OnEmpty, Truth};

verus! {

// ---- Names
/// The name of the parameter that has the value of a key.
pub open spec fn key_name(at: int) -> Text {
    "k"@ + decimal_text(at as nat)
}

/// The name of the column, of the module's own, that has what is found.
pub open spec fn hidden_name(at: int) -> Text {
    "$l"@ + decimal_text(at as nat)
}

// ---- What is found
/// Whether a cell of the file is the value of a key: an empty one is none.
pub open spec fn met(cell: Value, v: Value) -> bool {
    cell matches Value::Str(s) && as_text(v) == Some(s)
}

/// Whether a row of the file has the values under its key columns.
pub open spec fn row_met(columns: Seq<Text>, held: Seq<Value>, row: Record) -> bool {
    forall|j: int|
        0 <= j < columns.len() ==> met(
            full(held_at(row, column_of(#[trigger] columns[j]))),
            held[j],
        )
}

/// The rows of the file that the values find.
pub open spec fn hits(rows: Seq<Record>, columns: Seq<Text>, held: Seq<Value>) -> Seq<Record> {
    rows.filter(|row: Record| row_met(columns, held, row))
}

/// What the first of them has under a column.
pub open spec fn got(rows: Seq<Record>, column: Text) -> Value {
    if rows.len() == 0 {
        Value::Missing
    } else {
        full(held_at(rows[0], column_of(column)))
    }
}

/// A value as a list of what there is of it.
pub open spec fn as_list(v: Value) -> Value {
    Value::List(
        if v is Missing {
            Seq::empty()
        } else {
            seq![v]
        },
    )
}

/// The one row that the plan gives.
pub open spec fn found_row(rows: Seq<Record>, gives: Seq<Text>) -> Record {
    over(
        Seq::empty(),
        Seq::new(gives.len(), |k: int| (hidden_name(k), as_list(got(rows, gives[k])))),
    )
}

/// Whether the parameters have the values of the keys, one each at most.
pub open spec fn are_passed(params: Map<Text, Value>, held: Seq<Value>) -> bool {
    forall|i: int|
        0 <= i < held.len() ==> !(held[i] is List) && #[trigger] params.contains_pair(
            key_name(i),
            held[i],
        )
}

/// Whether a plan gives that row, where the values find one row of the file at most.
pub open spec fn finds(j: formal::Json, name: Text, columns: Seq<Text>, gives: Seq<Text>) -> bool {
    forall|w: World, p: means::Plan, here: Scope, held: Seq<Value>|
        #![trigger gives_table(w, p, here), says_plan(j, p), are_passed(here.params, held)]
        says_plan(j, p) && files_hold_texts(w.env) && are_passed(here.params, held) && held.len()
            == columns.len() && hits((w.env.references)(name), columns, held).len() <= 1 ==> {
            gives_table(w, p, here) matches Ok(out) && out.len() == 1 && out[0].row == found_row(
                hits((w.env.references)(name), columns, held),
                gives,
            )
        }
}

/// The columns that some pairs begin with.
pub(in crate::spl) open spec fn firsts(of: Seq<(String, String)>) -> Seq<Text> {
    of.map_values(|p: (String, String)| p.0@)
}

/// What is known of the test of a key column.
pub(in crate::spl) open spec fn is_key_test(test: Predicate, i: int, column: Text) -> bool {
    forall|w: World, here: Scope, v: Value|
        here.params.contains_pair(key_name(i), v) && !(v is List) && is_texty(
            held_at(here.row, column_of(column)),
        ) ==> #[trigger] true_when(
            w,
            test,
            here,
            met(full(held_at(here.row, column_of(column))), v),
        )
}

/// The same of each.
pub(in crate::spl) open spec fn are_key_tests(tests: Seq<Predicate>, columns: Seq<Text>) -> bool {
    &&& tests.len() == columns.len()
    &&& forall|i: int| 0 <= i < tests.len() ==> is_key_test(#[trigger] tests[i], i, columns[i])
}

/// Whether a term is worth the cell of a column that is not empty.
pub(in crate::spl) open spec fn is_full(term: Term, column: Text) -> bool {
    forall|w: World, here: Scope|
        is_texty(held_at(here.row, column_of(column))) ==> #[trigger] worth(
            w,
            term,
            here,
            full(held_at(here.row, column_of(column))),
        )
}

/// What is known of the test of a row.
pub(in crate::spl) open spec fn is_row_test(test: Predicate, columns: Seq<Text>) -> bool {
    forall|w: World, here: Scope, held: Seq<Value>|
        are_passed(here.params, held) && held.len() == columns.len() && (forall|i: int|
            0 <= i < columns.len() ==> is_texty(
                held_at(here.row, column_of(#[trigger] columns[i])),
            )) ==> #[trigger] true_when(w, test, here, row_met(columns, held, here.row))
}

/// Whether these aggregates are the lists of some columns.
pub(in crate::spl) open spec fn are_lists(
    aggs: Seq<Aggregate>,
    terms: Seq<Term>,
    columns: Seq<Text>,
) -> bool {
    &&& aggs.len() == columns.len()
    &&& terms.len() == columns.len()
    &&& forall|i: int|
        0 <= i < aggs.len() ==> (#[trigger] aggs[i]).formal() == aggregate_json(
            hidden_name(i),
            Agg::List(terms[i]),
        )
    &&& forall|i: int| 0 <= i < terms.len() ==> is_full(#[trigger] terms[i], columns[i])
}

} // verus!

// ---- The code
/// The name of the parameter that has the value of a key.
#[verus_spec(r => ensures r@ == key_name(at as int))]
pub(super) fn key_param(at: usize) -> String {
    let mut name = "k".to_owned();
    name.push_str(&decimal_of(at as u64));
    name
}

/// The name of the column that has what is found.
#[verus_spec(r => ensures r@ == hidden_name(at as int))]
pub(super) fn hidden(at: usize) -> String {
    let mut name = "$l".to_owned();
    name.push_str(&decimal_of(at as u64));
    name
}

/// The columns of the file that are read, each once.
// unproved(library): `sort` and `dedup` have no specification
#[verus_verify(external_body)]
#[verus_spec]
fn read_of(keys: &[(String, String)], outputs: &[(String, String)]) -> Vec<String> {
    let mut read: Vec<String> = keys.iter().chain(outputs).map(|(c, _)| own(c)).collect();
    read.sort();
    read.dedup();
    read
}

/// The test of each key column: it has the text of the value, in the same case.
#[verus_spec(r => ensures are_key_tests(r@, firsts(keys@)))]
fn key_tests(keys: &[(String, String)]) -> Vec<Predicate> {
    let mut tests: Vec<Predicate> = Vec::new();
    let mut i = 0;
    proof_decl! { let ghost columns = firsts(keys@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            columns == firsts(keys@),
            are_key_tests(tests@, columns.take(i as int)),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        let held = full_cell(&own(&keys[i].0));
        proof_decl! { let ghost cell = held; }
        let test = key_test(held, i);
        proof_decl! { let ghost (before, made) = (tests@, test); }
        tests.push(test);
        proof! {
            assert(columns[i as int] == keys@[i as int].0@);
            assert(is_key_test(made, i as int, columns[i as int])) by {
                assert forall|w: World, here: Scope, v: Value|
                    here.params.contains_pair(key_name(i as int), v) && !(v is List)
                        && is_texty(held_at(here.row, column_of(columns[i as int])))
                    implies #[trigger] true_when(
                    w, made, here, met(full(held_at(here.row, column_of(columns[i as int]))), v),
                ) by {
                    assert(worth(w, cell, here, full(held_at(here.row, column_of(columns[i as int])))));
                }
            }
            let (less, all) = (columns.take(i as int), columns.take(i + 1));
            assert forall|k: int| 0 <= k < tests@.len() implies is_key_test(#[trigger] tests@[k], k, all[k]) by {
                if k < i {
                    assert(before[k] == tests@[k] && less[k] == all[k]);
                }
            }
        }
        i += 1;
    }
    proof! { assert(columns.take(columns.len() as int) =~= columns); }
    tests
}

/// Whether a cell has the text of the value of a key.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, c: Value, v: Value|
            #![trigger worth(w, held, here, c), here.params.contains_pair(key_name(at as int), v)]
            worth(w, held, here, c) && here.params.contains_pair(key_name(at as int), v) && is_texty(c) && !(v is List)
                ==> true_when(w, r, here, met(c, v)),
)]
fn key_test(held: Term, at: usize) -> Predicate {
    let of = Term::param(&key_param(at));
    proof_decl! { let ghost (cell, given) = (held, of); }
    let how = How {
        all: false,
        every: None,
        converted: Some(As::Str),
        negated: false,
        missing: Truth::False,
    };
    let r = tested(held, Op::Eq(None), vec![of], how);
    proof! {
        assert forall|w: World, here: Scope, c: Value, v: Value|
            #![trigger worth(w, held, here, c), here.params.contains_pair(key_name(at as int), v)]
            worth(w, held, here, c) && here.params.contains_pair(key_name(at as int), v) && is_texty(c) && !(v is List)
                implies true_when(w, r, here, met(c, v)) by {
            assert(worth(w, given, here, v)) by {
                lemma_param_gives(w, key_name(at as int), here, v);
            }
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p)
                implies tells(w, p, here, met(c, v)) by {
                lemma_made_so_tells(w, p, cell, Op::Eq(None), seq![given], how, here, c, seq![v]);
                lemma_met_passes(w, how, c, v);
            }
        }
    }
    r
}

/// One test of them all.
#[verus_spec(r =>
    ensures
        forall|columns: Seq<Text>| #[trigger] are_key_tests(tests@, columns) ==> is_row_test(r, columns),
)]
fn row_test(tests: Vec<Predicate>) -> Predicate {
    proof_decl! { let ghost all = tests@; }
    let mut tests = tests;
    let one = if tests.len() == 1 { tests.pop() } else { None };
    let r = match one {
        Some(test) => test,
        None => Predicate::all(tests),
    };
    proof! {
        assert forall|names: Seq<Text>| #[trigger] are_key_tests(all, names) implies is_row_test(r, names) by {
            assert forall|w: World, here: Scope, held: Seq<Value>|
                are_passed(here.params, held) && held.len() == names.len() && (forall|i: int|
                    0 <= i < names.len() ==> is_texty(held_at(here.row, column_of(#[trigger] names[i]))))
                    implies #[trigger] true_when(w, r, here, row_met(names, held, here.row)) by {
                lemma_row_test(w, r, here, all, names, held);
            }
        }
    }
    r
}

/// Each column that is asked for, as a list.
#[verus_spec(r => ensures exists|terms: Seq<Term>| are_lists(r@, terms, firsts(outputs@)))]
fn lists(outputs: &[(String, String)]) -> Vec<Aggregate> {
    let mut aggs: Vec<Aggregate> = Vec::new();
    let mut i = 0;
    proof_decl! {
        let ghost columns = firsts(outputs@);
        let ghost mut terms = Seq::<Term>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= outputs@.len(),
            columns == firsts(outputs@),
            are_lists(aggs@, terms, columns.take(i as int)),
        decreases outputs@.len() - i,
    ))]
    while i < outputs.len() {
        let held = full_cell(&own(&outputs[i].0));
        proof_decl! { let ghost (term, were, before) = (held, terms, aggs@); }
        aggs.push(Aggregate::new(&hidden(i), Agg::List(held)));
        proof! {
            terms = terms.push(term);
            let (less, all) = (columns.take(i as int), columns.take(i + 1));
            assert(columns[i as int] == outputs@[i as int].0@);
            assert forall|k: int| 0 <= k < aggs@.len() implies (#[trigger] aggs@[k]).formal()
                == aggregate_json(hidden_name(k), Agg::List(terms[k])) by {
                if k < i {
                    assert(aggs@[k] == before[k] && terms[k] == were[k]);
                }
            }
            assert(is_full(term, columns[i as int]));
            assert forall|k: int| 0 <= k < terms.len() implies is_full(#[trigger] terms[k], all[k]) by {
                if k < i {
                    assert(terms[k] == were[k] && less[k] == all[k]);
                }
            }
        }
        i += 1;
    }
    proof! {
        assert(columns.take(columns.len() as int) =~= columns);
        assert(are_lists(aggs@, terms, columns));
    }
    aggs
}

/// The plan that finds the row.
#[verus_spec(r =>
    requires
        is_file(name@),
    ensures finds(r.formal(), name@, firsts(keys@), firsts(outputs@)),
)]
pub(super) fn finder(name: &str, keys: &[(String, String)], outputs: &[(String, String)]) -> Plan {
    proof_decl! { let ghost (columns, wanted) = (firsts(keys@), firsts(outputs@)); }
    let test = row_test(key_tests(keys));
    let aggs = lists(outputs);
    let file = Plan::reference(name, read_of(keys, outputs));
    proof_decl! { let ghost (meets, made, of) = (test, aggs@, file); }
    let some = file.filter(test);
    proof_decl! { let ghost left = some; }
    let r = some.group(Keys::None, aggs, OnEmpty::Row);
    proof! {
        let terms = choose|terms: Seq<Term>| are_lists(made, terms, wanted);
        assert(Keys::<(String, Term)>::None.options() =~= Seq::empty());
        assert(is_node(r.formal(), "group"@, group_members(left.formal(), each(made)))) by {
            let none = crate::made::each_pair(Seq::<(String, Term)>::empty());
            assert(none->List_0 =~= Seq::empty());
            assert(Keys::<(String, Term)>::None.of() =~= Seq::empty());
            assert(seq![("input"@, left.formal()), ("keys"@, none)] + Seq::<(Text, formal::Json)>::empty()
                + seq![("aggs"@, each(made))] + seq![("on_empty"@, OnEmpty::Row.formal())]
                =~= group_members(left.formal(), each(made)));
        }
        lemma_finds(r.formal(), left, of, meets, name@, columns, wanted, made, terms);
    }
    r
}

verus! {

/// The members of the plan.
spec fn group_members(input: formal::Json, aggs: formal::Json) -> Seq<(Text, formal::Json)> {
    seq![
        ("input"@, input),
        ("keys"@, formal::Json::List(Seq::empty())),
        ("aggs"@, aggs),
        ("on_empty"@, OnEmpty::Row.formal()),
    ]
}

/// The test of a cell for one value.
proof fn lemma_met_passes(w: World, how: How, c: Value, v: Value)
    requires
        !how.all,
        how.every is None,
        how.converted == Some(As::Str),
        !how.negated,
        how.missing is False,
        is_texty(c),
        !(v is List),
    ensures
        passes(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, how, c, seq![v]) == met(
            c,
            v,
        ),
{
    opentide_semantics::test::lemma_compared_alone(v);
    lemma_one_is_settled(v);
    let given = crate::tested::against(seq![v]);
    assert(given =~= seq![v]);
    let of = listed(one(c));
    assert(of =~= seq![c]);
    let test = crate::tested::asking(means::Op::Eq, Case::Exact, Some(As::Str));
    assert(compare(w.env, w.module.tokenizers, test, c, v) is True <==> met(c, v));
    assert(given[0] == v && of[0] == c);
}

/// A row passes the test of a row where it passes that of each key.
proof fn lemma_row_test(
    w: World,
    r: Predicate,
    here: Scope,
    tests: Seq<Predicate>,
    columns: Seq<Text>,
    held: Seq<Value>,
)
    requires
        are_key_tests(tests, columns),
        tests.len() == 1 && r == tests[0] || forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(tests, ps)),
        are_passed(here.params, held),
        held.len() == columns.len(),
        forall|i: int|
            0 <= i < columns.len() ==> is_texty(
                held_at(here.row, column_of(#[trigger] columns[i])),
            ),
    ensures
        true_when(w, r, here, row_met(columns, held, here.row)),
{
    let so = Seq::new(
        columns.len(),
        |i: int| met(full(held_at(here.row, column_of(columns[i]))), held[i]),
    );
    assert forall|i: int| 0 <= i < tests.len() implies true_when(
        w,
        #[trigger] tests[i],
        here,
        so[i],
    ) by {
        assert(is_key_test(tests[i], i, columns[i]));
        assert(here.params.contains_pair(key_name(i), held[i]));
        assert(is_texty(held_at(here.row, column_of(columns[i]))));
    }
    let all = row_met(columns, held, here.row);
    assert((forall|i: int| 0 <= i < so.len() ==> so[i]) == all) by {
        if all {
            assert forall|i: int| 0 <= i < so.len() implies so[i] by {
                assert(met(full(held_at(here.row, column_of(columns[i]))), held[i]));
            }
        }
        if forall|i: int| 0 <= i < so.len() ==> so[i] {
            assert forall|j: int| 0 <= j < columns.len() implies met(
                full(held_at(here.row, column_of(#[trigger] columns[j]))),
                held[j],
            ) by {
                assert(so[j]);
            }
        }
    }
    if tests.len() == 1 && r == tests[0] {
        assert(so[0] == all);
        assert(true_when(w, tests[0], here, so[0]));
    } else {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
            w,
            p,
            here,
            all,
        ) by {
            let ps = p->All_0;
            assert forall|i: int| 0 <= i < ps.len() implies tells(
                w,
                #[trigger] ps[i],
                here,
                so[i],
            ) by {
                assert(says(tests[i].formal(), ps[i]));
                assert(true_when(w, tests[i], here, so[i]));
            }
            lemma_all_tells(w, ps, here, so);
        }
    }
}

/// An aggregate that lists the values of a term.
proof fn lemma_list_aggregate(j: formal::Json, name: Text, of: Term, a: means::Aggregate)
    requires
        j == aggregate_json(name, Agg::List(of)),
        says_aggregate(j, a),
    ensures
        a.name == name,
        a.agg is List,
        !a.each && a.order is None && a.condition is None,
        a.max is None && a.estimate is None && a.empty is None,
        a.of matches Some(x) && says_term(of.formal(), x),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("elements");
    reveal_strlit("skip_missing");
    reveal_strlit("empty");
    reveal_strlit("order");
    reveal_strlit("max");
    reveal_strlit("estimate");
    reveal_strlit("list");
    let head = seq![("name"@, formal::Json::Str(name)), ("agg"@, formal::Json::Str("list"@))];
    let all = head.push(("of"@, of.formal()));
    let agg = Agg::List(of);
    assert(agg.says().1 =~= Seq::<(Seq<char>, formal::Json)>::empty());
    assert(agg.reads() == Some(of));
    assert(j->Object_0 =~= all);
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
    lemma_there(all, 2);
    assert(get(j, "where"@) is None);
    assert(get(j, "elements"@) is None);
    assert(get(j, "order"@) is None);
    assert(get(j, "max"@) is None);
    assert(get(j, "estimate"@) is None);
    assert(get(j, "empty"@) is None);
    lemma_aggregate_says(j, a);
    crate::made::nodes::lemma_agg_plain(j, a.agg, "list"@);
}

/// What such an aggregate says of the rows of the file that are found, one at most.
proof fn lemma_listed(
    w: World,
    a: means::Aggregate,
    rows: Tuples,
    at: Scope,
    column: Text,
    x: means::Term,
)
    requires
        a.agg is List,
        !a.each && a.order is None && a.condition is None,
        a.max is None && a.estimate is None && a.empty is None,
        a.of == Some(x),
        rows.len() <= 1,
        forall|i: int| 0 <= i < rows.len() ==> is_text_row((#[trigger] rows[i]).row),
        forall|here: Scope|
            is_texty(held_at(here.row, column_of(column))) ==> #[trigger] gives(
                w,
                x,
                here,
                full(held_at(here.row, column_of(column))),
            ),
    ensures
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            every(rows.len()),
            group_at(at).site,
            group_own(at),
        ) == Ok::<Value, Stop>(as_list(got(rows.map_values(|t: Tuple| t.row), column))),
{
    reveal(opentide_semantics::meaning::agg);
    let value = |row: Record| full(held_at(row, column_of(column)));
    let good = |row: Record| is_text_row(row);
    assert forall|there: Scope|
        #![trigger within(there, group_at(at))]
        within(there, group_at(at)) && good(there.row) implies gives(
        w,
        x,
        there,
        value(there.row),
    ) by {
        lemma_text_held(there.row, column);
    }
    lemma_exact_of_values(w, a, rows, at, value, good);
    let found = opentide_semantics::aggregate::exact(
        w.env,
        opentide_semantics::meaning::agg(w, a),
        rows,
        every(rows.len()),
        group_at(at).site,
        own_scope(a, group_own(at)),
    );
    let v = found->Ok_0.0;
    let order = choose|order: Seq<int>|
        #![trigger read_in(rows, value, order)]
        is_order(order, rows.len()) && v == aggregated(
            w.env,
            a,
            read_in(rows, value, order),
            present(read_in(rows, value, order)),
        );
    let read = read_in(rows, value, order);
    reveal_with_fuel(Seq::filter, 2);
    if rows.len() == 0 {
        assert(read =~= Seq::empty());
        assert(present(read) =~= Seq::empty());
    } else {
        let c = value(rows[0].row);
        lemma_text_held(rows[0].row, column);
        assert(order[0] == 0);
        assert(read =~= seq![c]);
        assert(read.drop_last() =~= Seq::empty());
        assert(present(read) =~= if c is Missing {
            Seq::empty()
        } else {
            seq![c]
        });
        assert(rows.map_values(|t: Tuple| t.row)[0] == rows[0].row);
    }
}

/// The cells of a row of texts are texts, by the way that a term reads them.
proof fn lemma_text_held(row: Record, column: Text)
    requires
        is_text_row(row),
    ensures
        is_texty(held_at(row, column_of(column))),
{
    lemma_text_cells(row);
    super::cells::lemma_reads_itself(row, column_of(column));
    assert(is_texty(super::cells::cell(row, column_of(column))));
}

/// The plan finds the row.
#[verifier::spinoff_prover]
proof fn lemma_finds(
    j: formal::Json,
    some: Plan,
    file: Plan,
    test: Predicate,
    name: Text,
    columns: Seq<Text>,
    wanted: Seq<Text>,
    aggs: Seq<Aggregate>,
    terms: Seq<Term>,
)
    requires
        is_node(j, "group"@, group_members(some.formal(), each(aggs))),
        forall|p: means::Plan| #[trigger]
            says_plan(some.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(file.formal(), *input) && says(test.formal(), condition)),
        exists|read: Seq<String>|
            is_node(
                file.formal(),
                "reference"@,
                seq![("name"@, formal::Json::Str(name)), ("columns"@, #[trigger] each(read))],
            ),
        is_row_test(test, columns),
        are_lists(aggs, terms, wanted),
        is_file(name),
    ensures
        finds(j, name, columns, wanted),
{
    assert forall|w: World, p: means::Plan, here: Scope, held: Seq<Value>|
        #![trigger gives_table(w, p, here), says_plan(j, p), are_passed(here.params, held)]
        says_plan(j, p) && files_hold_texts(w.env) && are_passed(here.params, held) && held.len()
            == columns.len() && hits((w.env.references)(name), columns, held).len()
            <= 1 implies gives_table(w, p, here) matches Ok(out) && out.len() == 1 && out[0].row
        == found_row(hits((w.env.references)(name), columns, held), wanted) by {
        lemma_finder_node(j, some.formal(), each(aggs), p);
        let q = *p->Group_input;
        lemma_found_rows(w, some, file, test, name, columns, q, here.part(0), held);
        let rows = gives_table(w, q, here.part(0))->Ok_0;
        let found = hits((w.env.references)(name), columns, held);
        assert(rows.map_values(|t: Tuple| t.row) =~= found);
        assert forall|k: int| 0 <= k < aggs.len() implies says_aggregate(
            (#[trigger] aggs[k]).formal(),
            p->Group_aggs[k],
        ) by {
            assert(each(aggs)->List_0[k] == aggs[k].formal());
        }
        lemma_one_found(w, p, here, rows, wanted, aggs, terms);
    }
}

/// The one row of the lists of what is found.
#[verifier::spinoff_prover]
proof fn lemma_one_found(
    w: World,
    p: means::Plan,
    here: Scope,
    rows: Tuples,
    wanted: Seq<Text>,
    aggs: Seq<Aggregate>,
    terms: Seq<Term>,
)
    requires
        p matches means::Plan::Group { input, names, keys, aggs: of, max_groups, on_empty, .. } && {
            &&& names.len() == 0
            &&& keys.terms.len() == 0
            &&& max_groups is None
            &&& on_empty == Some(means::Choice::Set(OnEmpty::Row))
            &&& gives_table(w, *input, here.part(0)) == Ok::<Tuples, Stop>(rows)
            &&& of.len() == aggs.len()
            &&& forall|k: int|
                0 <= k < aggs.len() ==> says_aggregate((#[trigger] aggs[k]).formal(), of[k])
        },
        are_lists(aggs, terms, wanted),
        rows.len() <= 1,
        forall|i: int| 0 <= i < rows.len() ==> is_text_row((#[trigger] rows[i]).row),
    ensures
        gives_table(w, p, here) matches Ok(out) && out.len() == 1 && out[0].row == found_row(
            rows.map_values(|t: Tuple| t.row),
            wanted,
        ),
{
    hide(aggregate);
    hide(got);
    let of = p->Group_aggs;
    let found = rows.map_values(|t: Tuple| t.row);
    let said = Seq::new(wanted.len(), |k: int| as_list(got(found, wanted[k])));
    assert forall|k: int| 0 <= k < of.len() implies #[trigger] aggregate(
        w.env,
        opentide_semantics::meaning::agg(w, of[k]),
        rows,
        every(rows.len()),
        group_at(here).site,
        group_own(here),
    ) == Ok::<Value, Stop>(said[k]) && of[k].name == hidden_name(k) by {
        lemma_one_list(w, aggs[k], terms[k], hidden_name(k), of[k], rows, here, wanted[k]);
    }
    lemma_one_row(w, p, here, rows, said);
    assert forall|k: int| 0 <= k < of.len() implies (#[trigger] of[k]).name == hidden_name(k) by {
        lemma_list_aggregate(aggs[k].formal(), hidden_name(k), terms[k], of[k]);
    }
    assert(Seq::new(of.len(), |k: int| (of[k].name, said[k])) =~= Seq::new(
        wanted.len(),
        |k: int| (hidden_name(k), as_list(got(found, wanted[k]))),
    ));
}

/// One of these lists.
proof fn lemma_one_list(
    w: World,
    made: Aggregate,
    term: Term,
    name: Text,
    a: means::Aggregate,
    rows: Tuples,
    here: Scope,
    column: Text,
)
    requires
        made.formal() == aggregate_json(name, Agg::List(term)),
        says_aggregate(made.formal(), a),
        is_full(term, column),
        rows.len() <= 1,
        forall|i: int| 0 <= i < rows.len() ==> is_text_row((#[trigger] rows[i]).row),
    ensures
        a.name == name,
        aggregate(
            w.env,
            opentide_semantics::meaning::agg(w, a),
            rows,
            every(rows.len()),
            group_at(here).site,
            group_own(here),
        ) == Ok::<Value, Stop>(as_list(got(rows.map_values(|t: Tuple| t.row), column))),
{
    lemma_list_aggregate(made.formal(), name, term, a);
    let x = a.of->Some_0;
    assert forall|there: Scope|
        is_texty(held_at(there.row, column_of(column))) implies #[trigger] gives(
        w,
        x,
        there,
        full(held_at(there.row, column_of(column))),
    ) by {
        assert(worth(w, term, there, full(held_at(there.row, column_of(column)))));
    }
    lemma_listed(w, a, rows, here, column, x);
}

/// The rows of the file that the test leaves.
#[verifier::spinoff_prover]
proof fn lemma_found_rows(
    w: World,
    some: Plan,
    file: Plan,
    test: Predicate,
    name: Text,
    columns: Seq<Text>,
    p: means::Plan,
    at: Scope,
    held: Seq<Value>,
)
    requires
        forall|p: means::Plan| #[trigger]
            says_plan(some.formal(), p) ==> (p matches means::Plan::Filter { input, condition }
                && says_plan(file.formal(), *input) && says(test.formal(), condition)),
        exists|read: Seq<String>|
            is_node(
                file.formal(),
                "reference"@,
                seq![("name"@, formal::Json::Str(name)), ("columns"@, #[trigger] each(read))],
            ),
        is_row_test(test, columns),
        is_file(name),
        says_plan(some.formal(), p),
        files_hold_texts(w.env),
        are_passed(at.params, held),
        held.len() == columns.len(),
    ensures
        gives_table(w, p, at) matches Ok(rows) && {
            let found = hits((w.env.references)(name), columns, held);
            &&& rows.len() == found.len()
            &&& forall|i: int|
                0 <= i < rows.len() ==> (#[trigger] rows[i]).row == found[i] && is_text_row(
                    rows[i].row,
                )
        },
{
    let read = choose|read: Seq<String>|
        is_node(
            file.formal(),
            "reference"@,
            seq![("name"@, formal::Json::Str(name)), ("columns"@, #[trigger] each(read))],
        );
    let members = seq![("name"@, formal::Json::Str(name)), ("columns"@, each(read))];
    reveal_strlit("name");
    reveal_strlit("node");
    reveal_strlit("columns");
    assert("name"@[1] == 'a' && "node"@[1] == 'o' && "columns"@.len() == 7);
    lemma_node(file.formal(), "reference"@, members);
    assert(members[0].0 == "name"@);
    assert(get(file.formal(), "name"@) == Some(formal::Json::Str(name)));
    if let means::Plan::Filter { input, condition } = p {
        lemma_reference_says(file.formal(), *input);
        reference_is(w, *input, at.part(0));
        let from = (w.env.references)(name);
        let all = unbacked(from.map_values(|row: Record| stored(row)));
        let holds = |row: Record| row_met(columns, held, row);
        let good = |row: Record| is_text_row(row);
        assert forall|i: int| 0 <= i < all.len() implies (#[trigger] all[i]).row == from[i] && good(
            all[i].row,
        ) by {
            assert(is_text_row(from[i]));
            lemma_text_cells(from[i]);
        }
        assert forall|here: Scope| within(here, at) && good(here.row) implies #[trigger] tells(
            w,
            condition,
            here,
            holds(here.row),
        ) by {
            assert forall|i: int| 0 <= i < columns.len() implies is_texty(
                held_at(here.row, column_of(#[trigger] columns[i])),
            ) by {
                lemma_text_held(here.row, columns[i]);
            }
            assert(true_when(w, test, here, row_met(columns, held, here.row)));
        }
        lemma_filter_on(w, p, at, holds, good);
        let so = |t: Tuple, row: Record| t.row == row && is_text_row(row);
        lemma_filters_beside(all, from, |t: Tuple| holds(t.row), holds, so);
        let rows = gives_table(w, p, at)->Ok_0;
        assert(rows == all.filter(|t: Tuple| holds(t.row)));
        assert(hits(from, columns, held) == from.filter(holds));
        assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] rows[i]).row == hits(
            from,
            columns,
            held,
        )[i] && is_text_row(rows[i].row) by {
            assert(so(rows[i], from.filter(holds)[i]));
        }
    }
}

/// What the plan is read as.
proof fn lemma_finder_node(j: formal::Json, input: formal::Json, aggs: formal::Json, p: means::Plan)
    requires
        is_node(j, "group"@, group_members(input, aggs)),
        aggs is List,
        says_plan(j, p),
    ensures
        p matches means::Plan::Group { input: q, names, keys, aggs: of, max_groups, on_empty, .. }
            && says_plan(input, *q) && names.len() == 0 && keys.terms.len() == 0 && of.len()
            == aggs->List_0.len() && (forall|k: int|
            0 <= k < of.len() ==> says_aggregate(aggs->List_0[k], #[trigger] of[k]))
            && max_groups is None && on_empty == Some(means::Choice::Set(OnEmpty::Row)),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("keys");
    reveal_strlit("aggs");
    reveal_strlit("on_empty");
    reveal_strlit("max_groups");
    let members = group_members(input, aggs);
    lemma_node(j, "group"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "keys"@ && members[2].0 == "aggs"@
        && members[3].0 == "on_empty"@);
    assert(get(j, "max_groups"@) is None);
    lemma_group_says(j, p);
    if let means::Plan::Group { names, keys, aggs: of, on_empty, .. } = p {
        assert(names.zip_with(keys.terms).len() == 0);
        lemma_set::<OnEmpty>(OnEmpty::Row, on_empty->0);
        assert forall|k: int| 0 <= k < of.len() implies says_aggregate(
            aggs->List_0[k],
            #[trigger] of[k],
        ) by {}
    }
}

/// Such a name is the module's own, none that a search reads, and each place has its own.
pub(in crate::spl) proof fn lemma_hidden_name(a: int, b: int)
    requires
        0 <= a,
        0 <= b,
    ensures
        !super::pins::is_read(hidden_name(a)),
        hidden_name(a) != super::pins::order_name(b),
        hidden_name(a) == hidden_name(b) ==> a == b,
        key_name(a) == key_name(b) ==> a == b,
{
    reveal_strlit("$order");
    reveal_strlit("$time");
    reveal_strlit("$arrived");
    reveal_strlit("$l");
    reveal_strlit("k");
    let (x, y) = (hidden_name(a), hidden_name(b));
    assert(x[0] == '$' && x[1] == 'l');
    assert(super::pins::order_name(b)[1] == 'o');
    assert("$time"@[1] == 't' && "$arrived"@[1] == 'a');
    if x == y {
        assert(decimal_text(a as nat) =~= x.skip(2));
        assert(decimal_text(b as nat) =~= y.skip(2));
        super::pins::lemma_decimal_once(a as nat, b as nat);
    }
    let (p, q) = (key_name(a), key_name(b));
    if p == q {
        assert(decimal_text(a as nat) =~= p.skip(1));
        assert(decimal_text(b as nat) =~= q.skip(1));
        super::pins::lemma_decimal_once(a as nat, b as nat);
    }
}

/// What stands under each of some names that are set at once.
proof fn lemma_set_each(names: Seq<Text>, values: Seq<Value>)
    requires
        names.len() == values.len(),
        forall|i: int, j: int| 0 <= i < j < names.len() ==> names[i] != names[j],
    ensures
        ({
            let set = Seq::new(names.len(), |k: int| (names[k], values[k]));
            &&& forall|i: int|
                0 <= i < names.len() ==> #[trigger] as_map(set).contains_pair(names[i], values[i])
            &&& forall|n: Text|
                as_map(set).contains_key(n) ==> exists|i: int|
                    0 <= i < names.len() && #[trigger] names[i] == n
        }),
    decreases names.len(),
{
    let set = Seq::new(names.len(), |k: int| (names[k], values[k]));
    if names.len() > 0 {
        let (a, b) = (names.drop_last(), values.drop_last());
        lemma_set_each(a, b);
        assert(set.drop_last() =~= Seq::new(a.len(), |k: int| (a[k], b[k])));
        let last = names.len() - 1;
        assert(set.last() == (names[last], values[last]));
        assert(as_map(set) == as_map(set.drop_last()).insert(names[last], values[last]));
        assert forall|i: int| 0 <= i < names.len() implies #[trigger] as_map(set).contains_pair(
            names[i],
            values[i],
        ) by {
            if i < last {
                assert(a[i] == names[i] && b[i] == values[i]);
                assert(as_map(set.drop_last()).contains_pair(a[i], b[i]));
                assert(names[i] != names[last]);
            }
        }
        assert forall|n: Text| as_map(set).contains_key(n) implies exists|i: int|
            0 <= i < names.len() && #[trigger] names[i] == n by {
            if n != names[last] {
                assert(as_map(set.drop_last()).contains_key(n));
                let i = choose|i: int| 0 <= i < a.len() && #[trigger] a[i] == n;
                assert(names[i] == n);
            }
        }
    }
}

/// The parameters that an `apply` passes in are the values under their names.
pub(in crate::spl) proof fn lemma_passed_in(
    at: Scope,
    here: Scope,
    params: Seq<(Text, means::Term)>,
    held: Seq<Value>,
)
    requires
        params.len() == held.len(),
        forall|i: int| 0 <= i < params.len() ==> (#[trigger] params[i]).0 == key_name(i),
        forall|i: int| 0 <= i < held.len() ==> !(#[trigger] held[i] is List),
        crate::told::applied::is_run_of(here, at, crate::told::applied::passed_in(params, held)),
    ensures
        are_passed(here.params, held),
{
    let names = Seq::new(params.len(), |i: int| key_name(i));
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies names[i] != names[j] by {
        lemma_hidden_name(i, j);
    }
    lemma_set_each(names, held);
    let set = Seq::new(params.len(), |k: int| (params[k].0, held[k]));
    assert(set =~= Seq::new(names.len(), |k: int| (names[k], held[k])));
    crate::told::applied::lemma_over_map(Seq::empty(), set);
    assert forall|i: int| 0 <= i < held.len() implies !(held[i] is List)
        && #[trigger] here.params.contains_pair(key_name(i), held[i]) by {
        assert(as_map(set).contains_pair(names[i], held[i]));
    }
}

/// A row beside the lists of what is found: they stand under their names, and nothing else
/// changes.
pub(in crate::spl) proof fn lemma_beside_found(row: Record, rows: Seq<Record>, wanted: Seq<Text>)
    requires
        is_plain_row(row),
        forall|k: int| 0 <= k < wanted.len() ==> is_texty(#[trigger] got(rows, wanted[k])),
    ensures
        ({
            let out = merged(row, found_row(rows, wanted));
            &&& is_plain_row(out)
            &&& forall|k: int|
                0 <= k < wanted.len() ==> cell(out, #[trigger] hidden_name(k)) == as_list(
                    got(rows, wanted[k]),
                )
            &&& forall|n: Text|
                (forall|k: int| 0 <= k < wanted.len() ==> #[trigger] hidden_name(k) != n)
                    ==> #[trigger] cell(out, n) == cell(row, n)
        }),
{
    let names = Seq::new(wanted.len(), |k: int| hidden_name(k));
    let values = Seq::new(wanted.len(), |k: int| as_list(got(rows, wanted[k])));
    let set = Seq::new(wanted.len(), |k: int| (hidden_name(k), as_list(got(rows, wanted[k]))));
    assert(set =~= Seq::new(names.len(), |k: int| (names[k], values[k])));
    assert forall|i: int, j: int| 0 <= i < j < names.len() implies names[i] != names[j] by {
        lemma_hidden_name(i, j);
    }
    lemma_set_each(names, values);
    let found = found_row(rows, wanted);
    lemma_over_map(Seq::empty(), set);
    assert(as_map(found) =~= as_map(set));
    let wins = |c: (Text, Value)| !(value_at(found, c.0) is Missing) || !holds(row, c.0);
    assert forall|i: int| 0 <= i < found.len() implies wins(#[trigger] found[i]) by {
        let n = found[i].0;
        lemma_key_at(found, n);
        lemma_keys(found, n);
        let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == n;
        assert(as_map(set).contains_pair(names[k], values[k]));
    }
    crate::told::lemma_all_stay(found, wins);
    let out = merged(row, found);
    assert(out == over(row, found));
    lemma_over_in_order(row, found);
    lemma_over_map(row, found);
    assert forall|k: int| 0 <= k < wanted.len() implies cell(out, #[trigger] hidden_name(k))
        == as_list(got(rows, wanted[k])) by {
        assert(names[k] == hidden_name(k));
        assert(as_map(set).contains_pair(names[k], values[k]));
    }
    assert forall|n: Text|
        (forall|k: int|
            0 <= k < wanted.len() ==> #[trigger] hidden_name(k) != n) implies #[trigger] cell(
        out,
        n,
    ) == cell(row, n) by {
        if as_map(set).contains_key(n) {
            let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == n;
            assert(hidden_name(k) == n);
        }
    }
    assert forall|n: Text| #[trigger] as_map(out).contains_key(n) implies is_flat(
        one(as_map(out)[n]),
    ) by {
        if as_map(set).contains_key(n) {
            let k = choose|k: int| 0 <= k < names.len() && #[trigger] names[k] == n;
            assert(as_map(set).contains_pair(names[k], values[k]));
            let c = got(rows, wanted[k]);
            assert(as_map(out)[n] == as_list(c));
            assert(is_texty(got(rows, wanted[k])));
            reveal_with_fuel(one, 3);
            if c is Missing {
                assert(one(as_list(c)) == as_list(c));
            } else {
                assert(one(as_list(c)) == c);
                assert(listed(c) =~= seq![c]);
            }
        } else {
            assert(as_map(row).contains_key(n));
        }
    }
}

} // verus!
