//! Context tables: whether a field has a value that one lists.
//!
//! What is proved: the lookup is true of a row exactly when `meaning` says that the
//! table has a row with the value, and a table is filled exactly when it has a row.
use opentide_core::ByteSpan;
use opentide_exabeam::reading::{Part, Says};
#[cfg(verus_keep_ghost)]
use opentide_mir::json;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json::as_text;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::sets;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, visible};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::nodes;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::fold;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{
    Record, Text, Value, column, lemma_one_is_settled, listed, one, two_to,
};
use vstd::prelude::*;

use super::glyphs::{same, unescaped};
#[cfg(verus_keep_ghost)]
use super::meaning::{self, Asked, looks_in, same_text};
use super::place::Lower;
#[cfg(verus_keep_ghost)]
use crate::esql::value::doubled;
use crate::esql::value::stored;
use crate::form::{
    Agg, Aggregate, Argument, Boxed, Constant, Keys, Op, Plan, Predicate, Term, Value as _, Why,
    list, object, text,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, box_says, dressed, each, each_pair, lemma_absent, lemma_dressed_plan, lemma_there,
    nodes::{aggregate_json, is_node, lemma_reference_says, says_aggregate},
    says, says_plan, says_term, written,
};
use crate::placed::{put, term};
use crate::session::Session;
use crate::tested::{How, tested};
#[cfg(verus_keep_ghost)]
use crate::tested::{asking, lemma_made_so_tells, passes};
#[cfg(verus_keep_ghost)]
use crate::told::lookup::{
    counts, counts_rows, lemma_count_aggregate, lemma_group_of_all, lemma_nothing_set,
    lemma_one_set, lemma_passing_rows, lemma_reference_rows, lemma_row_box_gives,
    lemma_scalar_count, lemma_scalar_with, lemma_some_passed, passed, rows_are, rows_of,
};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, answer, gives, lemma_constant_worth, tells, true_when, worth};
use crate::words::{As, Case, Depends, OnEmpty, OnFailure, Repeats, Truth};

/// A table that a filter looks in, and where it first does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone)]
pub struct Table {
    /// Its name.
    pub name: String,
    /// The column that is looked in; `None` for the table's own key.
    pub key: Option<String>,
    /// Where.
    pub at: ByteSpan,
}

verus! {

/// Whether one of some tables has this name.
pub open spec fn lists(of: Seq<Table>, name: Seq<char>) -> bool {
    exists|i: int| 0 <= i < of.len() && (#[trigger] of[i]).name@ == name
}

/// One more table adds its name.
proof fn lemma_lists_push(of: Seq<Table>, one: Table, name: Seq<char>)
    ensures
        lists(of.push(one), name) <==> lists(of, name) || one.name@ == name,
{
    if lists(of, name) {
        let i = choose|i: int| 0 <= i < of.len() && (#[trigger] of[i]).name@ == name;
        assert(of.push(one)[i] == of[i]);
    }
    if one.name@ == name {
        assert(of.push(one)[of.len() as int] == one);
    }
}

/// The same of a name that is borrowed.
pub open spec fn column_named(key: Option<&String>) -> Option<Text> {
    match key {
        Some(key) => Some(key@),
        None => None,
    }
}

/// The name of a column that may not be given.
pub open spec fn column_of(key: Option<String>) -> Option<Text> {
    match key {
        Some(key) => Some(key@),
        None => None,
    }
}

/// What the term that is looked at has in a row of a table, as a module reads it.
pub open spec fn held(e: Env, key: Option<Text>, row: Record) -> Value {
    match key {
        Some(key) => one(column(Value::Map(row), doubled(key))),
        None => answer(e, "key column"@, seq![Value::Map(visible(row))]),
    }
}

/// What a test compares with, for one value: the elements of a list, `missing`
/// for an empty one.
spec fn spread(v: Value) -> Seq<Value> {
    match one(v) {
        Value::List(items) => if items.len() == 0 {
            seq![Value::Missing]
        } else {
            items
        },
        v => seq![v],
    }
}

/// Values are compared as their text, in any letter case.
proof fn lemma_as_texts(w: World, a: Value, b: Value)
    ensures
        compare(
            w.env,
            w.module.tokenizers,
            asking(means::Op::Eq, Case::Simple, Some(As::Str)),
            a,
            b,
        ) is True <==> (as_text(a) matches Some(x) && as_text(b) matches Some(y) && fold(
            Case::Simple,
            x,
        ) == fold(Case::Simple, y)),
{
    lemma_one_is_settled(a);
    lemma_one_is_settled(b);
    assert(as_text(one(a)) == as_text(a));
    assert(as_text(one(b)) == as_text(b));
}

/// One value is compared with its elements.
proof fn lemma_compared_alone(own: Value)
    ensures
        opentide_semantics::test::compared_with(
            seq![own],
            opentide_semantics::words::Elements::Any,
        ) == spread(own),
{
    lemma_one_is_settled(own);
    let given = opentide_semantics::test::compared_with(
        seq![own],
        opentide_semantics::words::Elements::Any,
    );
    let each = seq![own].map_values(
        |v: Value|
            match one(v) {
                Value::List(items) => if items.len() == 0 {
                    seq![Value::Missing]
                } else {
                    items
                },
                v => seq![v],
            },
    );
    assert(each =~= seq![spread(own)]);
    reveal_with_fuel(Seq::flatten, 2);
    assert(each.drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(each.flatten() =~= spread(own));
    assert(given =~= spread(own));
}

/// Some element of one value equals some element of another exactly when the two
/// have the same text.
proof fn lemma_met_same(w: World, u: Value, own: Value)
    ensures
        (exists|i: int, j: int|
            0 <= i < listed(one(u)).len() && 0 <= j < spread(own).len() && compare(
                w.env,
                w.module.tokenizers,
                asking(means::Op::Eq, Case::Simple, Some(As::Str)),
                #[trigger] listed(one(u))[i],
                #[trigger] spread(own)[j],
            ) is True) == same_text(one(u), one(own)),
{
    lemma_one_is_settled(u);
    lemma_one_is_settled(own);
    lemma_one_is_settled(one(own));
    let given = spread(own);
    let test = asking(means::Op::Eq, Case::Simple, Some(As::Str));
    let a = listed(one(u));
    let b = listed(one(one(own)));
    assert forall|x: Value, y: Value|
        compare(w.env, w.module.tokenizers, test, x, y) is True <==> (as_text(x) matches Some(s)
            && as_text(y) matches Some(t) && fold(Case::Simple, s) == fold(Case::Simple, t)) by {
        lemma_as_texts(w, x, y);
    }
    assert(as_text(Value::Missing) is None);
    let met = exists|i: int, j: int|
        0 <= i < a.len() && 0 <= j < given.len() && compare(
            w.env,
            w.module.tokenizers,
            test,
            #[trigger] a[i],
            #[trigger] given[j],
        ) is True;
    if met {
        let (i, j) = choose|i: int, j: int|
            0 <= i < a.len() && 0 <= j < given.len() && compare(
                w.env,
                w.module.tokenizers,
                test,
                #[trigger] a[i],
                #[trigger] given[j],
            ) is True;
        assert(0 <= j < listed(one(own)).len() && listed(one(own))[j] == given[j]);
        assert(as_text(listed(one(u))[i]) is Some);
    }
    if same_text(one(u), one(own)) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < listed(one(u)).len() && 0 <= j < listed(one(own)).len() && (as_text(
                #[trigger] listed(one(u))[i],
            ) matches Some(x) && as_text(#[trigger] listed(one(own))[j]) matches Some(y) && fold(
                Case::Simple,
                x,
            ) == fold(Case::Simple, y));
        assert(0 <= j < given.len() && given[j] == listed(one(own))[j]);
        assert(compare(w.env, w.module.tokenizers, test, a[i], given[j]) is True);
    }
}

/// The test of the value that is looked for holds of a term exactly when the two
/// have the same text.
proof fn lemma_looked_passes(w: World, how: How, u: Value, own: Value)
    requires
        !how.all,
        how.every is None,
        how.converted == Some(As::Str),
        !how.negated,
        how.missing is False,
    ensures
        passes(w.env, w.module.tokenizers, means::Op::Eq, Case::Simple, how, u, seq![own])
            == same_text(one(u), one(own)),
{
    hide(same_text);
    hide(compare);
    lemma_one_is_settled(u);
    lemma_compared_alone(own);
    lemma_met_same(w, u, own);
    let given = spread(own);
    let test = asking(means::Op::Eq, Case::Simple, Some(As::Str));
    let a = listed(one(u));
    if one(u) is Missing {
        assert(a =~= seq![Value::Missing]);
        assert forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < given.len() implies !(compare(
            w.env,
            w.module.tokenizers,
            test,
            #[trigger] a[i],
            #[trigger] given[j],
        ) is True) by {
            lemma_as_texts(w, a[i], given[j]);
            assert(as_text(Value::Missing) is None);
        }
    }
    assert forall|i: int| 0 <= i < a.len() implies (#[trigger] crate::tested::beside(
        w.env,
        w.module.tokenizers,
        means::Op::Eq,
        Case::Simple,
        Some(As::Str),
        a[i],
        given,
        true,
        false,
    ) <==> exists|j: int|
        0 <= j < given.len() && compare(
            w.env,
            w.module.tokenizers,
            test,
            a[i],
            #[trigger] given[j],
        ) is True) by {}
}

/// A number of rows is above 0 exactly when it is not 0.
proof fn lemma_above_zero(w: World, how: How, n: nat)
    requires
        !how.all,
        how.every is None,
        how.converted is None,
        !how.negated,
        how.missing is False,
    ensures
        passes(
            w.env,
            w.module.tokenizers,
            means::Op::Gt,
            Case::Exact,
            how,
            Value::Int(n as int),
            seq![Value::Int(0)],
        ) == (n > 0),
{
    let zero = Value::Int(0);
    let count = Value::Int(n as int);
    let given = opentide_semantics::test::compared_with(
        seq![zero],
        opentide_semantics::words::Elements::Any,
    );
    let each = seq![zero].map_values(
        |v: Value|
            match one(v) {
                Value::List(items) => if items.len() == 0 {
                    seq![Value::Missing]
                } else {
                    items
                },
                v => seq![v],
            },
    );
    assert(each =~= seq![seq![zero]]);
    reveal_with_fuel(Seq::flatten, 2);
    assert(each.drop_first() =~= Seq::<Seq<Value>>::empty());
    assert(each.flatten() =~= seq![zero]);
    assert(given =~= seq![zero]);
    let test = asking(means::Op::Gt, Case::Exact, None);
    let unit = two_to(1074);
    lemma_two_to(1074);
    assert(n * unit > 0 <==> n > 0) by (nonlinear_arith)
        requires
            unit > 0,
    ;
    assert(0int * unit == 0) by (nonlinear_arith);
    assert(compare(w.env, w.module.tokenizers, test, count, zero) is True <==> n > 0);
    let a = listed(one(count));
    assert(a =~= seq![count]);
    assert(a[0] == count);
    assert(given[0] == zero);
}

/// A power of 2 is above 0.
proof fn lemma_two_to(n: nat)
    ensures
        two_to(n) > 0,
    decreases n,
{
    if n > 0 {
        lemma_two_to((n - 1) as nat);
    }
}

} // verus!

/// The table and the column that the names of a lookup give.
#[verus_spec(r =>
    ensures
        match r {
            Some((table, key)) => meaning::table_of(names@) == Some((table@, column_of(key))),
            None => meaning::table_of(names@) is None,
        },
)]
fn named(names: &[String]) -> Option<(String, Option<String>)> {
    if names.is_empty() || names.len() > 2 {
        return None;
    }
    proof! { reveal_strlit(""); }
    let table = unescaped(&names[0]);
    if same(&table, "") {
        proof! { assert(table@ =~= ""@); }
        return None;
    }
    proof! { assert(table@.len() != 0) by { if table@.len() == 0 { assert(table@ =~= ""@); } } }
    if names.len() == 1 {
        return Some((table, None));
    }
    let key = unescaped(&names[1]);
    if same(&key, "") {
        return None;
    }
    proof! { assert(key@.len() != 0) by { if key@.len() == 0 { assert(key@ =~= ""@); } } }
    Some((table, Some(key)))
}

/// Whether one of the tables has a name.
#[verus_spec(r =>
    ensures
        r == lists(found@, name@),
)]
fn listed_already(found: &[Table], name: &str) -> bool {
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == found@.map_values(|one: Table| &one),
            forall|i: int| 0 <= i < iter.index() ==> (#[trigger] found@[i]).name@ != name@,
    ))]
    for one in found {
        proof_decl! { let ghost i = iter.index() as int; }
        proof! { assert(*one == found@[i]); }
        if same(&one.name, name) {
            return true;
        }
    }
    false
}

/// Adds the tables that a filter looks in, each once.
#[verus_spec(
    ensures
        forall|name: Seq<char>| #[trigger] lists(final(found)@, name) <==> lists(old(found)@, name) || looks_in(*of, name),
    decreases *of,
)]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(clippy::collapsible_if, reason = "Verus takes no let-chains")
)]
pub fn tables(of: &Part, found: &mut Vec<Table>) {
    proof_decl! { let ghost start = found@; }
    match &of.says {
        Says::Or(parts) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == parts@.map_values(|part: Part| &part),
                    of.says == Says::Or(*parts),
                    forall|name: Seq<char>| #[trigger] lists(found@, name) <==> lists(start, name)
                        || exists|j: int| 0 <= j < iter.index() && looks_in(#[trigger] parts@[j], name),
            ))]
            for part in parts {
                proof_decl! {
                    let ghost i = iter.index() as int;
                    let ghost before = found@;
                }
                proof! {
                    assert(*part == parts@[i]);
                }
                tables(part, found);
                proof! {
                    assert forall|name: Seq<char>| #[trigger] lists(found@, name) <==> lists(start, name)
                        || exists|j: int| 0 <= j < i + 1 && looks_in(#[trigger] parts@[j], name) by {
                        assert(lists(found@, name) <==> lists(before, name) || looks_in(parts@[i], name));
                    }
                }
            }
        }
        Says::And(links) =>
        {
            #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
                invariant
                    iter.seq() == links@.map_values(|link: opentide_exabeam::reading::Link| &link),
                    of.says == Says::And(*links),
                    forall|name: Seq<char>| #[trigger] lists(found@, name) <==> lists(start, name)
                        || exists|j: int| 0 <= j < iter.index() && looks_in((#[trigger] links@[j]).part, name),
            ))]
            for link in links {
                proof_decl! {
                    let ghost i = iter.index() as int;
                    let ghost before = found@;
                }
                proof! {
                    assert(*link == links@[i]);
                }
                tables(&link.part, found);
                proof! {
                    assert forall|name: Seq<char>| #[trigger] lists(found@, name) <==> lists(start, name)
                        || exists|j: int| 0 <= j < i + 1 && looks_in((#[trigger] links@[j]).part, name) by {
                        assert(lists(found@, name) <==> lists(before, name) || looks_in(links@[i].part, name));
                    }
                }
            }
        }
        Says::Not(part) => tables(part, found),
        Says::In(_, names) => {
            if let Some((name, key)) = named(names) {
                if !listed_already(found, &name) {
                    let one = Table {
                        name,
                        key,
                        at: of.at,
                    };
                    proof! {
                        assert forall|other: Seq<char>| #[trigger] lists(start.push(one), other) <==> lists(start, other)
                            || one.name@ == other by {
                            lemma_lists_push(start, one, other);
                        }
                    }
                    found.push(one);
                }
            }
        }
        _ => {}
    }
}

/// The one row that says how many rows there are, in `n`.
#[verus_spec(r =>
    ensures
        forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) ==> counts(p) && says_plan(rows.formal(), *p->Group_input),
)]
fn counting(s: &Session<'_>, rows: Plan, at: ByteSpan) -> Plan {
    proof_decl! { let ghost input = rows.formal(); }
    let count = Aggregate::new("n", Agg::Rows);
    proof_decl! { let ghost made = count.formal(); }
    let count = count.at(s.place(at), s.via());
    proof_decl! { let ghost placed = count.formal(); }
    let aggs = vec![count];
    proof_decl! { let ghost listed_aggs = aggs@; }
    let grouped = rows.group(Keys::None, aggs, OnEmpty::Row);
    proof_decl! { let ghost node = grouped.formal(); }
    let r = grouped.at(s.place(at), s.via());
    proof! {
        let on = OnEmpty::Row;
        on.lemma_reads();
        let members = seq![
            ("input"@, input),
            ("keys"@, formal::Json::List(Seq::empty())),
            ("aggs"@, formal::Json::List(seq![placed])),
            ("on_empty"@, on.formal()),
        ];
        let none = Seq::<(String, Term)>::empty();
        assert(each_pair(none)->List_0 =~= Seq::<formal::Json>::empty());
        assert(each(listed_aggs)->List_0 =~= seq![placed]);
        assert(seq![("input"@, input), ("keys"@, each_pair(none))] + Seq::<(Seq<char>, formal::Json)>::empty()
            + seq![("aggs"@, each(listed_aggs))] + seq![("on_empty"@, on.formal())] =~= members);
        assert(is_node(node, "group"@, members));
        assert forall|p: means::Plan| #[trigger] says_plan(r.formal(), p) implies counts(p) && says_plan(input, *p->Group_input) by {
            lemma_dressed_plan(r.formal(), node, p);
            lemma_group_of_all(node, input, placed, on.formal(), p);
            lemma_rows_aggregate(made, placed, p->Group_aggs[0]);
        }
    }
    r
}

verus! {

/// What counts the rows is read as that, wherever it is written.
proof fn lemma_rows_aggregate(made: formal::Json, placed: formal::Json, a: means::Aggregate)
    requires
        made == aggregate_json("n"@, Agg::Rows),
        dressed(placed, made),
        says_aggregate(placed, a),
    ensures
        counts_rows(a),
{
    reveal_strlit("name");
    reveal_strlit("agg");
    reveal_strlit("of");
    reveal_strlit("where");
    reveal_strlit("estimate");
    reveal_strlit("at");
    reveal_strlit("via");
    reveal_strlit("written");
    let of = seq![("name"@, formal::Json::Str("n"@)), ("agg"@, formal::Json::Str("count"@))];
    assert(made->Object_0 =~= of);
    lemma_absent(of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(made, "of"@) is None);
    assert(get(made, "where"@) is None);
    assert(get(made, "estimate"@) is None);
    lemma_count_aggregate(placed, a);
}

} // verus!

/// Whether a count is above 0.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, n: nat| #[trigger] worth(w, count, here, Value::Int(n as int)) ==> true_when(w, r, here, n > 0),
)]
fn above_zero(s: &Session<'_>, count: Term, at: ByteSpan) -> Predicate {
    let number = Constant::Int(0);
    let zero = Term::constant(number);
    proof_decl! { let ghost (counted, nothing) = (count, zero); }
    let how = How {
        all: false,
        every: None,
        converted: None,
        negated: false,
        missing: Truth::False,
    };
    let made = tested(count, Op::Gt, vec![zero], how);
    proof_decl! { let ghost bare = made; }
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, n: nat| #[trigger] worth(w, counted, here, Value::Int(n as int)) implies true_when(w, r, here, n > 0) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, n > 0) by {
                assert(says(bare.formal(), p));
                lemma_constant_worth(w, number, nothing, here);
                lemma_made_so_tells(w, p, counted, Op::Gt, seq![nothing], how, here, Value::Int(n as int), seq![Value::Int(0)]);
                lemma_above_zero(w, how, n);
            }
        }
    }
    r
}

/// Whether a table has a row.
#[verus_spec(r =>
    ensures
        // `is` stands for the comparison, which a trigger cannot contain.
        forall|w: World, here: Scope, is: bool| admits(w.module, w.env) && (is <==> (w.env.references)(of.name@).len() > 0)
            ==> #[trigger] true_when(w, r, here, is),
)]
pub fn filled(s: &Session<'_>, of: &Table) -> Predicate {
    let columns: Vec<String> = match &of.key {
        Some(key) => vec![stored(key)],
        None => Vec::new(),
    };
    proof_decl! { let ghost named_columns = columns@; }
    let table = Plan::reference(&of.name, columns);
    proof_decl! { let ghost bare = table.formal(); }
    let table = table.at(s.place(of.at), s.via());
    proof_decl! { let ghost rows = table.formal(); }
    let one = counting(s, table, of.at);
    proof_decl! { let ghost plan = one.formal(); }
    let count = Term::scalar(one, "n");
    proof_decl! { let ghost scalar = count; }
    let r = above_zero(s, count, of.at);
    proof! {
        assert forall|w: World, here: Scope, is: bool| admits(w.module, w.env) && (is <==> (w.env.references)(of.name@).len() > 0)
            implies #[trigger] true_when(w, r, here, is) by {
            let n = rows_of(w, of.name@).len();
            assert forall|x: means::Term| #[trigger] says_term(scalar.formal(), x) implies gives(w, x, here, Value::Int(n as int)) by {
                let p = *x->Scalar_0;
                let input = *p->Group_input;
                assert(says_plan(rows, input));
                lemma_dressed_plan(rows, bare, input);
                lemma_reference(bare, of.name@, each(named_columns), input);
                assert forall|sc: Scope| #[trigger] rows_are(w, input, sc, n) by {
                    lemma_reference_rows(w, input, sc);
                }
                assert forall|there: Scope| #[trigger] alike(there, here) implies keys::set(Seq::empty(), sets(w, x->Scalar_2), there.part(0)) == Ok::<Record, Stop>(Seq::empty()) by {
                    lemma_nothing_set(w, x->Scalar_2, there.part(0));
                }
                lemma_scalar_count(w, x, here, Seq::empty(), n);
            }
            assert(worth(w, scalar, here, Value::Int(n as int)));
        }
    }
    r
}

verus! {

/// A `reference` is read as the table it names.
proof fn lemma_reference(j: formal::Json, name: Text, columns: formal::Json, p: means::Plan)
    requires
        is_node(j, "reference"@, seq![("name"@, formal::Json::Str(name)), ("columns"@, columns)]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Reference { name: of, .. } && of == name,
{
    reveal_strlit("node");
    reveal_strlit("name");
    reveal_strlit("columns");
    reveal_strlit("reference");
    let of = seq![
        ("node"@, formal::Json::Str("reference"@)),
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ];
    assert(seq![("node"@, formal::Json::Str("reference"@))] + seq![
        ("name"@, formal::Json::Str(name)),
        ("columns"@, columns),
    ] =~= of);
    lemma_there(of, 0);
    lemma_there(of, 1);
    assert(get(j, "node"@) == member(of, "node"@));
    assert(get(j, "name"@) == member(of, "name"@));
    lemma_reference_says(j, p);
}

} // verus!

/// The column that is looked in, as a term: the table's own key column is for
/// Exabeam to say, from the row.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope| admits(w.module, w.env) ==> #[trigger] worth(w, r, here, held(w.env, column_named(key), here.row)),
)]
fn looked_at(s: &Session<'_>, key: Option<&String>, at: ByteSpan) -> Term {
    let looked = match key {
        Some(key) => {
            let name = stored(key);
            let r = Term::field(&name, None);
            proof! {
                assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, here, held(w.env, Some(key@), here.row)) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, held(w.env, Some(key@), here.row)) by {
                        lemma_field_gives(w, x, here, doubled(key@));
                    }
                }
            }
            r
        }
        None => {
            let mut of = Boxed::new("key column", Why::Unresolved, vec![Argument::Row]);
            of.reads = Some(Depends::Args);
            of.same_answer = Some(Repeats::Always);
            of.on_failure = Some(OnFailure::Missing);
            proof_decl! { let ghost asked = of; }
            let r = Term::boxed(of);
            proof! {
                assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, here, held(w.env, None, here.row)) by {
                    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, held(w.env, None, here.row)) by {
                        let call = x->Opaque_0;
                        assert(box_says(asked, call));
                        lemma_row_box_gives(w, call, here);
                    }
                }
            }
            r
        }
    };
    proof_decl! { let ghost bare = looked; }
    let r = term(s, looked, at);
    proof! {
        assert forall|w: World, here: Scope| admits(w.module, w.env) implies #[trigger] worth(w, r, here, held(w.env, column_named(key), here.row)) by {
            assert(worth(w, bare, here, held(w.env, column_named(key), here.row)));
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, here, held(w.env, column_named(key), here.row)) by {
                assert(says_term(bare.formal(), x));
            }
        }
    }
    r
}

verus! {

/// A field has the row's value under its name.
proof fn lemma_field_gives(w: World, x: means::Term, at: Scope, name: Text)
    requires
        x == means::Term::Field(name, None),
    ensures
        gives(w, x, at, one(column(Value::Map(at.row), name))),
{
    reveal(opentide_semantics::meaning::term);
    reveal(gives);
}

/// A parameter has what is passed in under its name.
proof fn lemma_param_gives(w: World, x: means::Term, at: Scope, name: Text, own: Value)
    requires
        x == means::Term::Param(name),
        at.params.contains_pair(name, own),
    ensures
        gives(w, x, at, own),
{
    reveal(opentide_semantics::meaning::term);
    reveal(gives);
}

} // verus!

/// Whether the column that is looked in has the text of the value that is passed
/// in, in any letter case.
#[verus_spec(r =>
    ensures
        forall|w: World, here: Scope, u: Value, own: Value| worth(w, looked, here, u) && here.params.contains_pair("v"@, own)
            ==> #[trigger] true_when(w, r, here, same_text(one(u), one(own))),
)]
fn matching(s: &Session<'_>, looked: Term, at: ByteSpan) -> Predicate {
    proof_decl! { let ghost tested_of = looked; }
    let passed_in = Term::param("v");
    proof_decl! { let ghost given = passed_in; }
    let how = How {
        all: false,
        every: None,
        converted: Some(As::Str),
        negated: false,
        missing: Truth::False,
    };
    let case = crate::form::Choice::of(Case::Simple);
    proof_decl! { let ghost written_case = case; }
    let op = Op::Eq(Some(case));
    proof_decl! { let ghost asked = op; }
    let made = tested(looked, op, vec![passed_in], how);
    proof_decl! { let ghost bare = made; }
    let r = put(s, made, at);
    proof! {
        assert forall|w: World, here: Scope, u: Value, own: Value| worth(w, tested_of, here, u) && here.params.contains_pair("v"@, own)
            implies #[trigger] true_when(w, r, here, same_text(one(u), one(own))) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, here, same_text(one(u), one(own))) by {
                assert(says(bare.formal(), p));
                assert(worth(w, given, here, own)) by {
                    assert forall|x: means::Term| #[trigger] says_term(given.formal(), x) implies gives(w, x, here, own) by {
                        lemma_param_gives(w, x, here, "v"@, own);
                    }
                }
                lemma_made_so_tells(w, p, tested_of, asked, seq![given], how, here, u, seq![own]);
                Case::Simple.lemma_reads();
                assert(written_case.formal() == Case::Simple.formal());
                lemma_looked_passes(w, how, u, own);
            }
        }
    }
    r
}

#[verus_verify]
impl Lower<'_, '_> {
    /// `field IN "Table"."Column"`.
    #[expect(clippy::too_many_lines, reason = "most of them are its proof")]
    #[verus_spec(r =>
        ensures
            forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) ==> true_when(w, r, s, meaning::in_table(q, name@, names@, at)),
    )]
    pub fn lookup(&self, name: &str, names: &[String], at: ByteSpan) -> Predicate {
        let Some((table, key)) = named(names) else {
            let r = self.boxed("IN", Why::Unsupported, at);
            proof! {
                assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_table(q, name@, names@, at)) by {
                    assert(meaning::table_of(names@) is None);
                }
            }
            return r;
        };
        let column = self.shown.column(name);
        let value = self.read(&column, at);
        proof_decl! { let ghost read_value = value; }
        let looked = looked_at(self.s, key.as_ref(), at);
        proof_decl! { let ghost looked_term = looked; }
        let same = matching(self.s, looked, at);
        proof_decl! { let ghost test = same; }
        let columns: Vec<String> = match &key {
            Some(key) => vec![stored(key)],
            None => Vec::new(),
        };
        proof_decl! { let ghost named_columns = columns@; }
        let rows = Plan::reference(&table, columns);
        proof_decl! { let ghost bare = rows.formal(); }
        let rows = rows.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost reference = rows.formal(); }
        let rows = rows.filter(same);
        proof_decl! { let ghost filter = rows.formal(); }
        let rows = rows.at(self.s.place(at), self.s.via());
        proof_decl! { let ghost filtered = rows.formal(); }
        let counted = counting(self.s, rows, at);
        proof_decl! { let ghost plan = counted.formal(); }
        let members = vec![
            ("scalar", counted.json()),
            ("column", text("n")),
            ("params", list(vec![list(vec![text("v"), value.json()])])),
        ];
        proof_decl! { let ghost asked = members@; }
        let found = Term::from_json(object(members));
        proof_decl! { let ghost count = found; }
        let r = above_zero(self.s, found, at);
        proof! {
            let passing_in = read_value.formal();
            let two = formal::Json::List(seq![formal::Json::Str("v"@), passing_in]);
            let scalar = seq![
                ("scalar"@, plan),
                ("column"@, formal::Json::Str("n"@)),
                ("params"@, formal::Json::List(seq![two])),
            ];
            assert(written(asked) =~= scalar) by {
                let params = json(asked[2].1);
                assert(params->List_0.len() == 1);
                assert(params->List_0[0]->List_0 =~= two->List_0);
                assert(params->List_0 =~= seq![two]);
            }
            assert(count.formal() == formal::Json::Object(scalar));
            assert forall|q: Asked, w: World, s: Scope| #[trigger] self.fits(q, w, s) implies true_when(w, r, s, meaning::in_table(q, name@, names@, at)) by {
                let v = meaning::value_of(q, meaning::field_of(q, name@));
                let key_text = column_of(key);
                assert(column.means() == meaning::field_of(q, name@));
                assert(crate::exabeam::place::reads(w, read_value, s, v));
                let own = choose|own: Value| #[trigger] worth(w, read_value, s, own) && one(own) == v;
                let passes = |row: Record| same_text(one(held(w.env, key_text, row)), one(own));
                let stored_rows = rows_of(w, table@);
                let n = passed(stored_rows, passes, stored_rows.len());
                assert forall|x: means::Term| #[trigger] says_term(count.formal(), x) implies gives(w, x, s, Value::Int(n as int)) by {
                    lemma_scalar_with(plan, "n"@, "v"@, passing_in, x);
                    let p = *x->Scalar_0;
                    let params = x->Scalar_2;
                    let input = *p->Group_input;
                    assert(gives(w, params[0].1, s, own));
                    assert(says_plan(filtered, input));
                    lemma_dressed_plan(filtered, filter, input);
                    let inner = *input->Filter_input;
                    let condition = input->Filter_condition;
                    assert(says(test.formal(), condition));
                    lemma_dressed_plan(reference, bare, inner);
                    lemma_reference(bare, table@, each(named_columns), inner);
                    assert forall|here: Scope| here.params.contains_pair("v"@, own) implies #[trigger] tells(w, condition, here, passes(here.row)) by {
                        let u = held(w.env, key_text, here.row);
                        assert(worth(w, looked_term, here, u));
                        assert(true_when(w, test, here, same_text(one(u), one(own))));
                    }
                    let given = seq![("v"@, own)];
                    assert forall|sc: Scope| (given.len() == 1 ==> sc.params.contains_pair(given[0].0, given[0].1)) implies #[trigger] rows_are(w, input, sc, n) by {
                        lemma_passing_rows(w, input, sc, table@, own, passes);
                    }
                    assert forall|there: Scope| #[trigger] alike(there, s) implies keys::set(Seq::empty(), sets(w, params), there.part(0)) == Ok::<Record, Stop>(given) by {
                        lemma_gives_alike(w, params[0].1, s, there.part(0), own);
                        lemma_one_set(w, params, there.part(0), own);
                    }
                    lemma_scalar_count(w, x, s, given, n);
                }
                assert(worth(w, count, s, Value::Int(n as int)));
                lemma_some_passed(stored_rows, passes, stored_rows.len());
                let rows = (q.env.references)(table@);
                assert(stored_rows.len() == rows.len());
                assert forall|i: int| 0 <= i < rows.len() implies #[trigger] passes(stored_rows[i]) == same_text(meaning::looked_in(q, key_text, rows[i]), v) by {
                    assert(stored_rows[i] == nodes::stored(rows[i]));
                    lemma_looked_in(q, key_text, rows[i]);
                }
                assert(meaning::table_of(names@) == Some((table@, key_text)));
                assert((n > 0) == meaning::in_table(q, name@, names@, at)) by {
                    if n > 0 {
                        let i = choose|i: int| 0 <= i < stored_rows.len() && #[trigger] passes(stored_rows[i]);
                        assert(same_text(meaning::looked_in(q, key_text, rows[i]), v));
                    }
                    if meaning::in_table(q, name@, names@, at) {
                        let i = choose|i: int| 0 <= i < rows.len() && same_text(meaning::looked_in(q, key_text, #[trigger] rows[i]), v);
                        assert(passes(stored_rows[i]));
                    }
                }
            }
        }
        r
    }
}

verus! {

/// What a term has in one place it has wherever the same can be read.
proof fn lemma_gives_alike(w: World, x: means::Term, a: Scope, b: Scope, v: Value)
    requires
        gives(w, x, a, v),
        alike(b, a),
    ensures
        gives(w, x, b, v),
{
    reveal(gives);
    assert forall|here: Scope| #[trigger] alike(here, b) implies (opentide_semantics::meaning::term(
        w,
        x,
        here,
    ) matches Ok(u) && u == v) by {
        assert(alike(here, a));
    }
}

/// What `meaning` looks at in a row is what the module's term holds of it.
proof fn lemma_looked_in(q: Asked, key: Option<Text>, row: Record)
    ensures
        meaning::looked_in(q, key, row) == one(held(q.env, key, nodes::stored(row))),
{
    lemma_one_is_settled(
        column(
            Value::Map(nodes::stored(row)),
            match key {
                Some(key) => doubled(key),
                None => Seq::empty(),
            },
        ),
    );
}

} // verus!

#[cfg(test)]
mod tests {
    use opentide_core::ByteSpan;
    use opentide_exabeam::reading::{Link, Part, Says};

    use super::{named, tables};

    fn part(at: usize, says: Says) -> Part {
        Part {
            at: ByteSpan::new(at, at + 1),
            says,
        }
    }

    fn looks_in(at: usize, names: &[&str]) -> Part {
        let names = names.iter().map(|name| (*name).to_owned()).collect();
        part(at, Says::In("user".to_owned(), names))
    }

    #[test]
    fn a_lookup_names_one_table_and_at_most_one_column() {
        for (names, expected) in [
            (&[][..], None),
            (&["Users"][..], Some(("Users", None))),
            (&["Users", "name"][..], Some(("Users", Some("name")))),
            (&[""][..], None),
            (&["Users", ""][..], None),
            (&["Users", "name", "more"][..], None),
        ] {
            let names: Vec<String> = names.iter().map(|name| (*name).to_owned()).collect();
            let given = named(&names);
            let given = given
                .as_ref()
                .map(|(table, key)| (table.as_str(), key.as_deref()));
            assert_eq!(given, expected, "{names:?}");
        }
    }

    #[test]
    fn each_table_is_added_once_where_it_is_first_looked_in() {
        let link = Link {
            joined: true,
            bare: true,
            part: looks_in(20, &["a"]),
        };
        let filter = part(
            0,
            Says::Or(vec![
                looks_in(1, &["a", "x"]),
                part(9, Says::Not(Box::new(looks_in(10, &["b"])))),
                part(19, Says::And(vec![link])),
            ]),
        );
        let mut found = Vec::new();
        tables(&filter, &mut found);
        let found: Vec<_> = found
            .iter()
            .map(|table| (table.name.as_str(), table.key.as_deref(), table.at))
            .collect();
        assert_eq!(
            found,
            [
                ("a", Some("x"), ByteSpan::new(1, 2)),
                ("b", None, ByteSpan::new(10, 11)),
            ]
        );
    }
}
