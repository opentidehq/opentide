//! What the proofs of `order.rs` and of the commands of `rows.rs` that order rows are made of.
//!
//! Only ghost code: a normal build has none of it.
use opentide_mir::json;
use opentide_semantics::demand::read_from;
use opentide_semantics::env::{Env, Fate, Scope, Table as Tuples, Tuple, is_order, taken};
use opentide_semantics::form;
use opentide_semantics::function::{call, function, type_name};
use opentide_semantics::json as formal;
use opentide_semantics::kept_columns::lemma_over;
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::nodes::staying;
use opentide_semantics::spelled::inner_of;
use opentide_semantics::text::fold;
use opentide_semantics::value::{
    Record, Text, Value, column, holds, listed, one, over, place, value_at,
};
use opentide_semantics::words::{Dir, Place};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::kind::Kind;
use super::super::meaning::core;
use super::Keys;
use super::flows::{
    Hunting, Knows, Ordering, beside, carried, carries, flow_of, hunted, is_map, is_ours,
    lemma_itself, lemma_made_less, lemma_made_name, lemma_map_makes, lemma_placed, makes, mapped,
    mapped_by, neat, neat_key, nth_name, put_in_order, puts_beside, rank_of, starts, ways_of,
};
use super::flows::{after_knows, does_so, lemma_then, made_at, orders};
use super::meaning::rows::{null_place, rank_value};
use super::meaning::{
    Flow, Hunted, alike as same_cols, cell, first_rows, in_turn, keys_of, same_rows, seen,
};
use crate::called::{
    lemma_arguments_give, lemma_call_gives, lemma_called, lemma_calls, lemma_option,
};
use crate::form::From;
use crate::form::Value as _;
use crate::form::{Json, Op, Order, Predicate, Term, Unknown};
use crate::made::nodes::{by_whom, lemma_keep_says};
use crate::made::nodes::{is_node, lemma_map_says, lemma_order, lemma_order_key, says_order};
use crate::made::says_plan;
use crate::made::{
    Reads as _, call_json, cases_say, compares, dressed, each, each_pair, lemma_dressed,
    lemma_dressed_term, lemma_usual, open_json, put_in, says, says_function, says_term, terms_say,
};
use crate::told::algebra::lemma_choose_gives;
use crate::told::fields::lemma_open_option;
use crate::told::first_in;
use crate::told::plans::{Names, ground, lemma_node};
use crate::told::rows::{directions, set_on};
use crate::told::rows::{is_sorted, lemma_keep_sorted_on, stands, within};
use crate::told::second as told_second;
use crate::told::{
    alike, gives, lemma_known, lemma_plain_gives, lemma_test_tells, lemma_type_gives, meets, tells,
    true_when, type_said, usual, worth,
};
use crate::words::{Case, Truth};
use opentide_s1ql::hunt::Does;
use opentide_semantics::canonical::get;
use opentide_semantics::keys::as_keys;
use opentide_semantics::meaning::table as gives_table;

verus! {

/// Whether a term is what a column of a row holds, on every row.
pub open spec fn reads_column(r: Term, name: Text) -> bool {
    forall|w: World, here: Scope| #[trigger] worth(w, r, here, one(cell(here.row, name)))
}

/// A field where a query writes something is a read of its column.
pub proof fn lemma_field_read(r: Term, bare: formal::Json, name: Text)
    requires
        dressed(r.formal(), bare),
        forall|x: means::Term| #[trigger]
            says_term(bare, x) ==> x == means::Term::Field(name, None),
    ensures
        reads_column(r, name),
{
    assert forall|w: World, here: Scope| #[trigger]
        worth(w, r, here, one(cell(here.row, name))) by {
        assert forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) implies crate::told::gives(
            w,
            x,
            here,
            one(cell(here.row, name)),
        ) by {
            lemma_dressed_term(r.formal(), bare, x);
            lemma_plain_gives(w, x, here, one(cell(here.row, name)));
        }
    }
}

// ---- The size of a value
/// How many values a value holds, itself counted.
pub open spec fn values_in(of: formal::Json) -> nat
    decreases of, 1nat,
{
    1 + match of {
        formal::Json::List(items) => in_items(items),
        formal::Json::Object(members) => in_members(members),
        _ => 0,
    }
}

/// The same of the items of a list, together.
pub open spec fn in_items(of: Seq<formal::Json>) -> nat
    decreases of, 0nat,
{
    if of.len() == 0 {
        0
    } else {
        in_items(of.drop_last()) + values_in(of.last())
    }
}

/// The same of the members of an object.
pub open spec fn in_members(of: Seq<(Text, formal::Json)>) -> nat
    decreases of, 0nat,
{
    if of.len() == 0 {
        0
    } else {
        in_members(of.drop_last()) + values_in(of.last().1)
    }
}

/// The same of the values that are still to be counted.
pub open spec fn open_values(of: Seq<&Json>) -> nat
    decreases of.len(),
{
    if of.len() == 0 {
        0
    } else {
        open_values(of.drop_last()) + values_in(json(*of.last()))
    }
}

// ---- Rows with columns set
/// A place of a record is inside it.
pub proof fn lemma_place_inside(r: Record, name: Text)
    ensures
        -1 <= place(r, name) < r.len(),
    decreases r.len(),
{
    if r.len() > 0 && r.last().0 != name {
        lemma_place_inside(r.drop_last(), name);
    }
}

/// A record has no name that none of its columns has.
pub proof fn lemma_not_held(r: Record, name: Text)
    requires
        forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 != name,
    ensures
        !holds(r, name),
    decreases r.len(),
{
    if r.len() > 0 {
        assert(r[r.len() - 1].0 != name);
        assert forall|i: int| 0 <= i < r.drop_last().len() implies (#[trigger] r.drop_last()[i]).0
            != name by {
            assert(r.drop_last()[i] == r[i]);
        }
        lemma_not_held(r.drop_last(), name);
    }
}

/// The place of a name that one column alone has is that column's.
pub proof fn lemma_place_alone(r: Record, j: int)
    requires
        0 <= j < r.len(),
        forall|i: int| 0 <= i < r.len() && i != j ==> (#[trigger] r[i]).0 != r[j].0,
    ensures
        place(r, r[j].0) == j,
    decreases r.len(),
{
    if j != r.len() - 1 {
        assert(r[r.len() - 1].0 != r[j].0);
        let less = r.drop_last();
        assert(less[j] == r[j]);
        assert forall|i: int| 0 <= i < less.len() && i != j implies (#[trigger] less[i]).0
            != less[j].0 by {
            assert(less[i] == r[i]);
        }
        lemma_place_alone(less, j);
    }
}

/// A column that is set, under a name that no other that is set has, holds its value.
pub proof fn lemma_cell_set(row: Record, set: Record, j: int)
    requires
        0 <= j < set.len(),
        forall|i: int| 0 <= i < set.len() && i != j ==> (#[trigger] set[i]).0 != set[j].0,
    ensures
        cell(over(row, set), set[j].0) == set[j].1,
{
    reveal(column);
    lemma_place_alone(set, j);
    lemma_over(row, set, set[j].0);
}

/// Whether no column of a record has a name, nor what stands before a dot of it.
pub open spec fn unread(set: Record, name: Text) -> bool {
    forall|i: int|
        0 <= i < set.len() ==> (#[trigger] set[i]).0 != name && forall|at: int|
            0 <= at < name.len() && name[at] == '.' ==> set[i].0 != #[trigger] name.take(at)
}

/// What is set beside a column, under names that it is not read by, leaves what it holds.
pub proof fn lemma_cell_over(row: Record, set: Record, name: Text)
    requires
        unread(set, name),
    ensures
        cell(over(row, set), name) == cell(row, name),
{
    reveal(column);
    lemma_not_held(set, name);
    lemma_over(row, set, name);
    lemma_below_over(row, set, name, name.len());
}

/// The same of what stands behind a prefix of the name.
proof fn lemma_below_over(row: Record, set: Record, name: Text, most: nat)
    requires
        unread(set, name),
    ensures
        opentide_semantics::value::below(Value::Map(over(row, set)), name, most)
            == opentide_semantics::value::below(Value::Map(row), name, most),
    decreases most,
{
    reveal(column);
    if most > 1 && most <= name.len() {
        let at = most - 1;
        lemma_below_over(row, set, name, at as nat);
        if name[at] == '.' {
            let prefix = name.take(at);
            assert forall|i: int| 0 <= i < set.len() implies (#[trigger] set[i]).0 != prefix by {}
            lemma_not_held(set, prefix);
            lemma_over(row, set, prefix);
            lemma_place_inside(row, prefix);
            lemma_place_inside(over(row, set), prefix);
        }
    }
}

/// Two numbers of the lowering's names that are written alike are one.
pub proof fn lemma_nth_alone(what: Text, a: nat, b: nat)
    requires
        nth_name(what, a) == nth_name(what, b),
    ensures
        a == b,
{
    lemma_decimal(a);
    lemma_decimal(b);
    assert(nth_name(what, a).skip(what.len() as int) =~= decimal_of(a));
    assert(nth_name(what, b).skip(what.len() as int) =~= decimal_of(b));
}

/// The digits of a number.
pub open spec fn decimal_of(n: nat) -> Text {
    opentide_semantics::text::decimal(n)
}

/// A value that a row stands by is no list of one, where it is made of none.
pub proof fn lemma_rank_settled(s: Hunted, kind: Option<Kind>, v: Value)
    ensures
        one(rank_value(s, kind, one(v))) == rank_value(s, kind, one(v)),
{
    reveal(opentide_semantics::function::call);
    reveal(opentide_semantics::function::function);
    opentide_semantics::value::lemma_one_is_settled(v);
}

// ---- A `map` that sets columns of the lowering's own
/// A `map` that sets columns, and lets all others stay, is read as that.
#[verifier::spinoff_prover]
pub proof fn lemma_map_node(
    j: formal::Json,
    from: formal::Json,
    set: Seq<(String, Term)>,
    p: means::Plan,
)
    requires
        is_node(j, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
        says_plan(j, p),
    ensures
        p matches means::Plan::Map { input, set: made, keep, drop } && says_plan(from, *input)
            && keep is None && drop.names.len() == 0 && drop.like.len() == 0 && made.len()
            == set.len() && forall|i: int|
            0 <= i < made.len() ==> (#[trigger] made[i]).0 == set[i].0@ && says_term(
                set[i].1.formal(),
                made[i].1,
            ),
{
    reveal_strlit("node");
    reveal_strlit("input");
    reveal_strlit("set");
    reveal_strlit("keep");
    reveal_strlit("keep_like");
    reveal_strlit("drop");
    reveal_strlit("drop_like");
    let members = seq![("input"@, from), ("set"@, each_pair(set))];
    assert("node"@[0] == 'n' && "keep"@[0] == 'k' && "drop"@[0] == 'd');
    lemma_node(j, "map"@, members);
    assert(members[0].0 == "input"@ && members[1].0 == "set"@);
    assert(get(j, "input"@) == Some(from));
    assert(get(j, "set"@) == Some(each_pair(set)));
    assert(get(j, "keep"@) is None);
    assert(get(j, "keep_like"@) is None);
    assert(get(j, "drop"@) is None);
    assert(get(j, "drop_like"@) is None);
    lemma_map_says(j, p);
    let all = each_pair(set)->List_0;
    let made = p->Map_set;
    assert forall|i: int| 0 <= i < made.len() implies (#[trigger] made[i]).0 == set[i].0@
        && says_term(set[i].1.formal(), made[i].1) by {
        assert(all[i] == crate::made::pair(set[i]));
    }
}

/// A row that keeps all its columns is itself.
pub proof fn lemma_stays(row: Record, drop: means::Naming)
    requires
        drop.names.len() == 0,
        drop.like.len() == 0,
    ensures
        staying(row, None, drop) == row,
    decreases row.len(),
{
    reveal(Seq::filter);
    if row.len() > 0 {
        lemma_stays(row.drop_last(), drop);
        assert(!drop.names.contains(row.last().0));
        assert(row.drop_last().push(row.last()) =~= row);
    }
}

/// The columns of a `map`, each with its value.
pub open spec fn values_set(set: Seq<(String, Term)>, values: Seq<Value>) -> Record {
    Seq::new(set.len(), |i: int| (set[i].0@, values[i]))
}

/// A `map` that sets columns of the lowering's own, by which the rows stand as they stood,
/// leaves the table with columns beside.
pub proof fn lemma_map_beside(
    r: formal::Json,
    bare: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    k: Knows,
    l: Knows,
    set: Seq<(String, Term)>,
    values: spec_fn(World, Record) -> Seq<Value>,
)
    requires
        dressed(r, bare),
        is_node(bare, "map"@, seq![("input"@, from), ("set"@, each_pair(set))]),
        forall|w: World, here: Scope, i: int|
            carries(w, names) && 0 <= i < set.len() ==> #[trigger] worth(
                w,
                set[i].1,
                here,
                values(w, here.row)[i],
            ),
        forall|i: int| 0 <= i < set.len() ==> is_ours((#[trigger] set[i]).0@),
        forall|w: World, row: Record| #[trigger]
            carries(w, names) ==> rank_of(
                hunted(ground(w), of),
                l,
                #[trigger] over(row, values_set(set, values(w, row))),
            ) == rank_of(hunted(ground(w), of), k, row),
        forall|s: Hunted| #[trigger] ways_of(s, l) == ways_of(s, k),
        l == (Knows { keys: l.keys, ..k }),
    ensures
        forall|terms: Seq<Term>| #[trigger] makes(r, from, names, terms, puts_beside(of, k, l)),
{
    let read = |w: World, found: Seq<Value>, row: Record| values(w, row);
    let made = |w: World, found: Seq<Value>, row: Record|
        over(row, values_set(set, values(w, row)));
    assert forall|terms: Seq<Term>| #[trigger]
        makes(r, from, names, terms, puts_beside(of, k, l)) by {
        assert forall|p: means::Plan| #[trigger] says_plan(bare, p) implies is_map(
            p,
            from,
            names,
            terms,
            read,
            made,
        ) by {
            lemma_map_node(bare, from, set, p);
            let sets = p->Map_set;
            assert forall|w: World, here: Scope, found: Seq<Value>, i: int|
                carries(w, names) && super::flows::plain(here) && #[trigger] super::flows::found_at(
                    w,
                    terms,
                    found,
                ) && 0 <= i < sets.len() implies #[trigger] gives(
                w,
                sets[i].1,
                here,
                read(w, found, here.row)[i],
            ) by {
                assert(worth(w, set[i].1, here, values(w, here.row)[i]));
                assert(says_term(set[i].1.formal(), sets[i].1));
            }
            assert forall|w: World, found: Seq<Value>, row: Record| #[trigger]
                made(w, found, row) == set_on(
                    row,
                    sets,
                    p->Map_keep,
                    p->Map_drop,
                    read(w, found, row),
                ) by {
                lemma_stays(row, p->Map_drop);
                assert(Seq::new(sets.len(), |i: int| (sets[i].0, values(w, row)[i])) =~= values_set(
                    set,
                    values(w, row),
                ));
            }
        }
        lemma_map_makes(bare, from, names, terms, read, made);
        lemma_placed(r, bare, from, names, terms, mapped_by(made));
        assert forall|w: World, found: Seq<Value>, rows: Seq<Tuple>, out: Seq<Tuple>|
            carries(w, names) && #[trigger] mapped_by(made)(
                w,
                found,
                rows,
                out,
            ) implies puts_beside(of, k, l)(w, found, rows, out) by {
            let s = hunted(ground(w), of);
            let each_row = |row: Record| made(w, found, row);
            assert(out == mapped(rows, each_row));
            assert(ways_of(s, l) == ways_of(s, k));
            let (a, b) = (super::flows::flow_of(s, k, rows), super::flows::flow_of(s, l, out));
            assert forall|i: int| 0 <= i < out.len() implies (#[trigger] b.rows[i]).rank
                == a.rows[i].rank by {
                let row = rows[i].row;
                assert(out[i].row == over(row, values_set(set, values(w, row))));
                assert(carries(w, names));
            }
            assert forall|i: int, name: Text|
                0 <= i < out.len() && !is_ours(name) implies #[trigger] value_at(out[i].row, name)
                == value_at(rows[i].row, name) by {
                let row = rows[i].row;
                let more = values_set(set, values(w, row));
                assert forall|n: int| 0 <= n < more.len() implies (#[trigger] more[n]).0
                    != name by {
                    assert(is_ours(set[n].0@));
                }
                lemma_not_held(more, name);
                lemma_over(row, more, name);
            }
        }
        lemma_made_less(r, from, names, terms, mapped_by(made), puts_beside(of, k, l));
    }
}

// ---- What a key of an order is
/// The words by which a `lower` is read, and what a text is called.
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

/// The lowering of letters that an environment takes (`case-mapping`).
pub open spec fn lowering(w: World) -> means::Function {
    means::Function::Lower {
        case: means::Choice::Set(
            if told_second(w.env, "powerquery:case-mapping"@) {
                Case::Full
            } else {
                Case::Simple
            },
        ),
    }
}

/// What a text is ranked by is what the meaning says it is.
pub proof fn lemma_ranked(s: Hunted, w: World, kind: Option<Kind>, v: Value)
    requires
        s.env == w.env,
        kind == Some(Kind::Text) || (kind is None && v is Str),
    ensures
        rank_value(s, kind, v) == core(w.env, lowering(w), seq![v]),
{
    spelled!("powerquery" ":" "case-mapping" "powerquery:case-mapping");
    assert("powerquery"@ + ":"@ + "case-mapping"@ =~= "powerquery:case-mapping"@);
}

/// `lower` with the letter case that is open lowers what its argument is.
#[verifier::spinoff_prover]
pub proof fn lemma_lowered(
    w: World,
    at: Scope,
    r: Term,
    first: formal::Json,
    bare: formal::Json,
    of: Term,
    why: Unknown,
    v: Value,
)
    requires
        first == call_json("lower"@, each(seq![of])),
        put_in(
            first,
            "case"@,
            open_json(why, formal::Json::List(seq![Case::Simple.formal(), Case::Full.formal()])),
            bare,
        ),
        dressed(r.formal(), bare),
        why.name() == "powerquery:case-mapping"@,
        worth(w, of, at, v),
    ensures
        worth(w, r, at, core(w.env, lowering(w), seq![v])),
{
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        core(w.env, lowering(w), seq![v]),
    ) by {
        spelled!("lower" "upper" "case" "simple" "full" "call" "args" "lists" "field" "const");
        lemma_dressed_term(r.formal(), bare, x);
        let args = each(seq![of]);
        let option = open_json(
            why,
            formal::Json::List(seq![Case::Simple.formal(), Case::Full.formal()]),
        );
        lemma_calls("lower"@, args);
        lemma_option(first, "lower"@, args, "case"@, option, bare);
        let deep = lemma_called(bare, "lower"@, args, x);
        reveal(form::function_form);
        reveal(form::lower_form);
        let c = form::option::<Case>(option)->0;
        assert(form::option::<Case>(option) == Some(c));
        lemma_open_option::<Case>(why, Case::Simple, Case::Full, c);
        assert(taken(w.env, c) == lowering(w)->Lower_case->Set_0);
        let f = x->Call_0;
        let xs = x->Call_1;
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        let all = core(w.env, lowering(w), seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            inner_of(w, f, here),
        ) == Fate::<Value>::Ok(all) by {
            lemma_lower_call(w.env, c, lowering(w)->Lower_case->Set_0, v, inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, seq![v], all);
    }
}

/// `lower` gives a value, and the same for a case that is open as for the one it is.
proof fn lemma_lower_call(
    e: Env,
    open: means::Choice<Case>,
    settled: Case,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        taken(e, open) == settled,
    ensures
        call(e, means::Function::Lower { case: open }, seq![v], false, inner) == Fate::<Value>::Ok(
            core(e, means::Function::Lower { case: means::Choice::Set(settled) }, seq![v]),
        ),
{
    reveal(call);
    reveal(function);
}

/// Whether a `type_of` is `"string"` says whether its value is a text.
#[verifier::spinoff_prover]
pub proof fn lemma_is_text(
    w: World,
    at: Scope,
    of: Term,
    read: Term,
    typed: formal::Json,
    string: Term,
    constant: formal::Json,
    test: Predicate,
    text: Predicate,
    v: Value,
)
    requires
        worth(w, of, at, v),
        dressed(read.formal(), typed),
        forall|x: means::Term| #[trigger]
            says_term(typed, x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of]),
                xs,
            ) && says_function(call_json("type_of"@, each(seq![of])), f)),
        dressed(string.formal(), constant),
        forall|x: means::Term| #[trigger]
            says_term(constant, x) ==> x == means::Term::Const(Value::Str("string"@)),
        compares(
            test.formal(),
            read.formal(),
            Op::Eq(None),
            each(seq![string]),
            Truth::False.formal(),
        ),
        dressed(text.formal(), test.formal()),
    ensures
        true_when(w, text, at, v is Str),
{
    spelled!("missing" "bool" "int" "real" "string" "time" "duration" "ip" "list" "map" "type_of");
    assert forall|p: means::Predicate| #[trigger] says(text.formal(), p) implies tells(
        w,
        p,
        at,
        v is Str,
    ) by {
        lemma_dressed(text.formal(), test.formal(), p);
        lemma_usual(
            test.formal(),
            read.formal(),
            Op::Eq(None),
            each(seq![string]),
            Truth::False.formal(),
            p,
        );
        let t = p->Test_0;
        Truth::False.lemma_reads();
        assert(usual(t));
        lemma_dressed_term(read.formal(), typed, t.test);
        let f = t.test->Call_0;
        let xs = t.test->Call_1;
        lemma_known("type_of"@, each(seq![of]), f);
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        lemma_type_gives(w, xs, at, v);
        let all = each(seq![string])->List_0;
        assert(all[0] == string.formal());
        assert(says_term(string.formal(), t.values[0]));
        lemma_dressed_term(string.formal(), constant, t.values[0]);
        let word = Value::Str("string"@);
        lemma_plain_gives(w, t.values[0], at, word);
        let values = seq![word];
        lemma_test_tells(w, t, at, type_said(v), values);
        let items = listed(one(type_said(v)));
        assert(items =~= seq![type_said(v)]);
        assert(meets(w, t, type_said(v), word) <==> v is Str) by {
            if v is Missing {
            } else {
                let name = type_name(v);
                assert(fold(Case::Exact, name) == name);
                assert(fold(Case::Exact, "string"@) == "string"@);
                assert(name == "string"@ <==> v is Str) by {
                    assert("string"@[0] == 's' && "string"@.len() == 6);
                    assert("missing"@.len() == 7 && "bool"@.len() == 4 && "int"@.len() == 3);
                    assert("real"@.len() == 4 && "time"@.len() == 4 && "duration"@.len() == 8);
                    assert("ip"@.len() == 2 && "list"@.len() == 4 && "map"@.len() == 3);
                }
            }
        }
        assert((exists|i: int, j: int|
            0 <= i < items.len() && 0 <= j < values.len() && #[trigger] meets(
                w,
                t,
                items[i],
                values[j],
            )) <==> v is Str) by {
            assert(items[0] == type_said(v) && values[0] == word);
        }
    }
}

/// The value where it is a text, lowered, and else as it is: what it is ranked by.
pub proof fn lemma_either(
    w: World,
    at: Scope,
    r: Term,
    made: formal::Json,
    text: Predicate,
    lower: Term,
    of: Term,
    v: Value,
)
    requires
        dressed(r.formal(), made),
        forall|x: means::Term| #[trigger]
            says_term(made, x) ==> ((x matches means::Term::Choose(ps, other) && cases_say(
                seq![(text, lower)],
                ps,
            ) && (other matches Some(y) && says_term(of.formal(), *y)))),
        true_when(w, text, at, v is Str),
        v is Str ==> worth(w, lower, at, core(w.env, lowering(w), seq![v])),
        worth(w, of, at, v),
    ensures
        worth(
            w,
            r,
            at,
            if v is Str {
                core(w.env, lowering(w), seq![v])
            } else {
                v
            },
        ),
{
    let out = if v is Str {
        core(w.env, lowering(w), seq![v])
    } else {
        v
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        out,
    ) by {
        lemma_dressed_term(r.formal(), made, x);
        let cases = x->Choose_0;
        let other = x->Choose_1;
        assert(says(seq![(text, lower)][0].0.formal(), cases[0].0));
        assert(says_term(seq![(text, lower)][0].1.formal(), cases[0].1));
        let so = seq![v is Str];
        lemma_choose_gives(
            w,
            cases,
            other,
            at,
            if v is Str {
                0int
            } else {
                1int
            },
            so,
            out,
        );
    }
}

// ---- An order over keys
/// How keys are ordered where where a null stands is open (`null_place`).
pub open spec fn asked_ways(s: Hunted, keys: Seq<(Term, Dir)>) -> Seq<(Dir, Place)> {
    Seq::new(keys.len(), |k: int| (keys[k].1, null_place(s, keys[k].1)))
}

/// An order whose null has one of two places is read as an environment takes it.
pub proof fn lemma_open_order(
    order: Order,
    up: Unknown,
    down: Unknown,
    keys: Seq<(Term, Dir)>,
    s: Hunted,
    e: Env,
    o: means::Choice<Seq<means::OrderKey>>,
)
    requires
        order.0@.len() == keys.len(),
        forall|k: int|
            0 <= k < keys.len() ==> (#[trigger] order.0@[k]).1.formal() == keys[k].1.formal()
                && order.0@[k].2.formal() == open_json(
                if keys[k].1 is Desc {
                    down
                } else {
                    up
                },
                formal::Json::List(seq![Place::First.formal(), Place::Last.formal()]),
            ),
        up.name() == "powerquery:null-order"@,
        down.name() == "powerquery:null-order-descending"@,
        s.env == e,
        says_order(order.formal(), o),
    ensures
        o matches means::Choice::Set(ks) && directions(e, ks) == asked_ways(s, keys),
{
    spelled!("powerquery:" "null-order" "powerquery:null-order" "first" "last");
    spelled!("null-order-descending" "powerquery:null-order-descending");
    assert("powerquery:"@ + "null-order"@ =~= up.name());
    assert("powerquery:"@ + "null-order-descending"@ =~= down.name());
    lemma_order(order, o);
    let ks = o->Set_0;
    assert forall|k: int| 0 <= k < ks.len() implies #[trigger] directions(e, ks)[k] == asked_ways(
        s,
        keys,
    )[k] by {
        let one = order.0@[k];
        let why = if keys[k].1 is Desc {
            down
        } else {
            up
        };
        lemma_order_key(one, ks[k]);
        keys[k].1.lemma_reads();
        Place::First.lemma_reads();
        Place::Last.lemma_reads();
        lemma_open_option::<Place>(why, Place::First, Place::Last, ks[k].missing);
    }
    assert(directions(e, ks) =~= asked_ways(s, keys));
}

/// An order whose null is first is read so.
pub proof fn lemma_first_order(order: Order, e: Env, o: means::Choice<Seq<means::OrderKey>>)
    requires
        forall|k: int|
            0 <= k < order.0@.len() ==> (#[trigger] order.0@[k]).2.formal()
                == Place::First.formal(),
        says_order(order.formal(), o),
    ensures
        o matches means::Choice::Set(ks) && ks.len() == order.0@.len() && forall|k: int|
            0 <= k < ks.len() ==> taken(e, (#[trigger] ks[k]).missing) == Place::First,
{
    lemma_order(order, o);
    let ks = o->Set_0;
    assert forall|k: int| 0 <= k < ks.len() implies taken(e, (#[trigger] ks[k]).missing)
        == Place::First by {
        lemma_order_key(order.0@[k], ks[k]);
        Place::First.lemma_reads();
    }
}

/// The direction that a key of an order was made with is the one read.
pub proof fn lemma_directed(
    order: Order,
    e: Env,
    o: means::Choice<Seq<means::OrderKey>>,
    k: int,
    dir: Dir,
)
    requires
        says_order(order.formal(), o),
        0 <= k < order.0@.len(),
        order.0@[k].1.formal() == dir.formal(),
    ensures
        o matches means::Choice::Set(ks) && ks.len() == order.0@.len() && taken(e, ks[k].dir)
            == dir,
{
    lemma_order(order, o);
    lemma_order_key(order.0@[k], o->Set_0[k]);
    dir.lemma_reads();
}

// ---- A table that stands as it stood
/// A plan is made of itself, where what is known of its table orders the rows as before: it is
/// the same, or the keys of a `group` that has none are columns now.
pub proof fn lemma_same_table(j: formal::Json, names: Names, of: Hunting, k: Knows, l: Knows)
    requires
        l == k || (k.keys matches Ordering::Grouped(keys) && keys.len() == 0 && l == put_in_order(k)
            && !k.sorted),
    ensures
        forall|terms: Seq<Term>| #[trigger] makes(j, j, names, terms, puts_beside(of, k, l)),
{
    assert forall|terms: Seq<Term>| #[trigger] makes(j, j, names, terms, puts_beside(of, k, l)) by {
        assert forall|w: World, found: Seq<Value>, rows: Seq<Tuple>| #[trigger]
            puts_beside(of, k, l)(w, found, rows, rows) by {
            let s = hunted(ground(w), of);
            assert(ways_of(s, l) =~= ways_of(s, k));
            let (a, b) = (flow_of(s, k, rows), flow_of(s, l, rows));
            assert forall|i: int| 0 <= i < rows.len() implies (#[trigger] b.rows[i]).rank
                == a.rows[i].rank by {
                assert(rank_of(s, l, rows[i].row) =~= rank_of(s, k, rows[i].row));
            }
        }
        lemma_itself(j, names, terms, puts_beside(of, k, l));
    }
}

// ---- The columns of an order after a command that keeps no other ones
/// The keys that are known, as `flows` has them.
pub(in crate::s1ql) open spec fn ordering_of(keys: Keys) -> Ordering {
    match keys {
        Keys::Columns(keys) => Ordering::By(keys@.map_values(|k: (String, Dir)| (k.0@, k.1))),
        Keys::Grouped(keys) => Ordering::Grouped(
            keys@.map_values(|k: (String, Option<Kind>)| (k.0@, k.1)),
        ),
    }
}

/// Whether the key at `k` stays under its name: it is one of the lowering's own.
pub open spec fn stays(known: Knows, k: int) -> bool {
    known.keys matches Ordering::By(keys) && 0 <= k < keys.len() && is_ours(keys[k].0)
}

/// Whether a term is what a row stands by at the key `k`.
pub open spec fn holds_key(names: Names, of: Hunting, known: Knows, term: Term, k: int) -> bool {
    forall|w: World, here: Scope|
        carries(w, names) ==> #[trigger] worth(
            w,
            term,
            here,
            rank_of(hunted(ground(w), of), known, here.row)[k],
        )
}

/// Whether a column that is set is the copy of one of the keys of the order.
pub open spec fn copies_key(names: Names, of: Hunting, known: Knows, set: (String, Term)) -> bool {
    exists|k: int|
        0 <= k < carried(known.keys).len() && set.0@ == nth_name("$keep"@, k as nat) && (
        #[trigger] carried(known.keys)[k]).0 == set.0@ && !stays(known, k) && holds_key(
            names,
            of,
            known,
            set.1,
            k,
        )
}

/// Whether a name that is kept is that of a key that stays.
pub open spec fn keeps_key(known: Knows, name: String) -> bool {
    is_ours(name@) && exists|k: int|
        0 <= k < carried(known.keys).len() && name@ == (#[trigger] carried(known.keys)[k]).0
            && stays(known, k)
}

/// Whether the key at `k` is where `carried` put it: a name that is kept, or a column that is
/// set with what a row stands by.
pub open spec fn key_seen(
    names: Names,
    of: Hunting,
    known: Knows,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
    k: int,
) -> bool {
    let name = carried(known.keys)[k].0;
    if stays(known, k) {
        exists|j: int| 0 <= j < keep.len() && (#[trigger] keep[j])@ == name
    } else {
        exists|i: int|
            0 <= i < set.len() && (#[trigger] set[i]).0@ == name && holds_key(
                names,
                of,
                known,
                set[i].1,
                k,
            )
    }
}

/// What `Making::carried` appends: `set` has a column for each key that is copied, with what a
/// row stands by there, and `keep` the names of the keys that stay. After the `map` with them
/// each key of `carried(known.keys)` holds what the row stood by.
pub open spec fn carried_into(
    names: Names,
    of: Hunting,
    known: Knows,
    set: Seq<(String, Term)>,
    keep: Seq<String>,
) -> bool {
    &&& forall|i: int| 0 <= i < set.len() ==> copies_key(names, of, known, #[trigger] set[i])
    &&& forall|i: int, j: int|
        0 <= i < j < set.len() ==> (#[trigger] set[i]).0@ != (#[trigger] set[j]).0@
    &&& forall|j: int| 0 <= j < keep.len() ==> keeps_key(known, #[trigger] keep[j])
    &&& forall|k: int|
        0 <= k < carried(known.keys).len() ==> #[trigger] key_seen(names, of, known, set, keep, k)
}

/// The keys that are carried are columns that a table can have.
pub proof fn lemma_carried_neat(known: Knows, after: Knows)
    requires
        neat(known),
        after.keys == Ordering::By(carried(known.keys)),
    ensures
        neat(after),
{
    let keys = carried(known.keys);
    assert forall|k: int| 0 <= k < keys.len() implies neat_key(#[trigger] keys[k].0, k) by {
        match known.keys {
            Ordering::By(old_keys) => {
                assert(neat_key(old_keys[k].0, k));
                if !is_ours(old_keys[k].0) {
                    lemma_made_name("$keep"@, k as nat);
                }
            },
            Ordering::Grouped(_) => {
                lemma_made_name("$keep"@, k as nat);
            },
        }
    }
}

// ---- Which columns are written again
/// A key's name begins with `$` where it is one of the lowering's own.
pub proof fn lemma_hidden_ours(name: Text, k: int)
    requires
        neat_key(name, k),
    ensures
        (name.len() > 0 && name[0] == '$') == is_ours(name),
{
}

/// What `shield` keeps at `n`: the key's own name, or `$keep{n}` where its name is written over.
pub open spec fn shielded(
    given: Seq<(String, Dir)>,
    names: Seq<String>,
    kept: Seq<(String, Dir)>,
    copied: Seq<int>,
    n: int,
) -> bool {
    &&& kept[n].1 == given[n].1
    &&& if copied.contains(n) {
        kept[n].0@ == nth_name("$keep"@, n as nat)
    } else {
        &&& kept[n].0@ == given[n].0@
        &&& (given[n].0@.len() > 0 && given[n].0@[0] == '$') || forall|m: int|
            0 <= m < names.len() ==> !read_from(given[n].0@, (#[trigger] names[m])@)
    }
}

/// The columns that `shield` sets: `$keep{n}` for each key at `n` that is copied.
pub open spec fn shield_sets(copied: Seq<int>, sets: Seq<(String, Term)>) -> bool {
    &&& sets.len() == copied.len()
    &&& forall|m: int|
        #![trigger copied[m]]
        #![trigger sets[m]]
        0 <= m < sets.len() ==> 0 <= copied[m] && sets[m].0@ == nth_name("$keep"@, copied[m] as nat)
    &&& forall|a: int, b: int|
        0 <= a < b < sets.len() ==> #[trigger] copied[a] < #[trigger] copied[b]
}

/// The keys that `shield` leaves are columns that a table can have.
pub proof fn lemma_shield(
    k: Knows,
    l: Knows,
    given: Seq<(String, Dir)>,
    names: Seq<String>,
    kept: Seq<(String, Dir)>,
    copied: Seq<int>,
    sets: Seq<(String, Term)>,
)
    requires
        neat(k),
        k.keys == Ordering::By(given.map_values(|x: (String, Dir)| (x.0@, x.1))),
        l == (Knows { keys: l.keys, ..k }),
        l.keys == Ordering::By(kept.map_values(|x: (String, Dir)| (x.0@, x.1))),
        kept.len() == given.len(),
        forall|n: int| 0 <= n < given.len() ==> #[trigger] shielded(given, names, kept, copied, n),
    ensures
        neat(l),
{
    assert forall|n: int| 0 <= n < l.keys->By_0.len() implies neat_key(
        #[trigger] l.keys->By_0[n].0,
        n,
    ) by {
        assert(shielded(given, names, kept, copied, n));
        assert(neat_key(k.keys->By_0[n].0, n));
        if copied.contains(n) {
            lemma_made_name("$keep"@, n as nat);
        }
    }
}

/// A row stands where it stood once `shield`'s columns are set.
pub proof fn lemma_shielded_rank(
    s: Hunted,
    k: Knows,
    l: Knows,
    given: Seq<(String, Dir)>,
    names: Seq<String>,
    kept: Seq<(String, Dir)>,
    copied: Seq<int>,
    sets: Seq<(String, Term)>,
    row: Record,
)
    requires
        neat(k),
        k.keys == Ordering::By(given.map_values(|x: (String, Dir)| (x.0@, x.1))),
        l == (Knows { keys: l.keys, ..k }),
        l.keys == Ordering::By(kept.map_values(|x: (String, Dir)| (x.0@, x.1))),
        kept.len() == given.len(),
        shield_sets(copied, sets),
        forall|n: int| 0 <= n < given.len() ==> #[trigger] shielded(given, names, kept, copied, n),
    ensures
        rank_of(
            s,
            l,
            over(
                row,
                values_set(
                    sets,
                    Seq::new(copied.len(), |m: int| one(cell(row, given[copied[m]].0@))),
                ),
            ),
        ) == rank_of(s, k, row),
{
    let values = Seq::new(copied.len(), |m: int| one(cell(row, given[copied[m]].0@)));
    let more = values_set(sets, values);
    let out = over(row, more);
    assert forall|n: int| 0 <= n < given.len() implies #[trigger] rank_of(s, l, out)[n] == rank_of(
        s,
        k,
        row,
    )[n] by {
        assert(shielded(given, names, kept, copied, n));
        let name = given[n].0@;
        assert(neat_key(k.keys->By_0[n].0, n));
        if copied.contains(n) {
            let m = choose|m: int| 0 <= m < copied.len() && copied[m] == n;
            assert forall|j: int| 0 <= j < more.len() && j != m implies (#[trigger] more[j]).0
                != more[m].0 by {
                if more[j].0 == more[m].0 {
                    assert(sets[j].0@ == sets[m].0@);
                    lemma_nth_alone("$keep"@, copied[j] as nat, copied[m] as nat);
                    if j < m {
                        assert(copied[j] < copied[m]);
                    } else {
                        assert(copied[m] < copied[j]);
                    }
                }
            }
            lemma_cell_set(row, more, m);
            opentide_semantics::value::lemma_one_is_settled(cell(row, name));
        } else {
            assert(unread(more, name)) by {
                reveal_strlit("$keep");
                assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).0 != name
                    && !(starts(name, more[j].0) && name.len() > more[j].0.len()
                    && name[more[j].0.len() as int] == '.') by {
                    let at = copied[j];
                    assert(more[j].0 == sets[j].0@);
                    lemma_made_name("$keep"@, at as nat);
                    let set = nth_name("$keep"@, at as nat);
                    if name == set || (starts(name, set) && name.len() > set.len()
                        && name[set.len() as int] == '.') {
                        assert(starts(set, "$keep"@)) by {
                            assert(set.take(5) =~= "$keep"@);
                        }
                        assert(name.take(5) =~= set.take(5)) by {
                            assert(name.take(set.len() as int) =~= set);
                        }
                        assert(starts(name, "$keep"@));
                        assert(name == nth_name("$keep"@, n as nat));
                        assert(name[0] == '$');
                        assert(is_ours(name));
                        assert(!name.contains('.'));
                        if name != set {
                            assert(name.contains('.'));
                        } else {
                            lemma_nth_alone("$keep"@, n as nat, at as nat);
                        }
                    }
                }
            }
            lemma_cell_over(row, more, name);
        }
    }
    assert(rank_of(s, l, out) =~= rank_of(s, k, row));
}

/// Whether `carried` has seen to the key at `n`.
pub open spec fn taken_on(known: Knows, kept: Seq<String>, copied: Seq<int>, n: int) -> bool {
    if stays(known, n) {
        exists|j: int| 0 <= j < kept.len() && (#[trigger] kept[j])@ == carried(known.keys)[n].0
    } else {
        copied.contains(n)
    }
}

/// A key that is seen to stays so as more are.
pub proof fn lemma_taken_on(
    known: Knows,
    kept: Seq<String>,
    copied: Seq<int>,
    more_kept: Seq<String>,
    more_copied: Seq<int>,
    n: int,
)
    requires
        taken_on(known, kept, copied, n),
        kept.len() <= more_kept.len(),
        forall|j: int| 0 <= j < kept.len() ==> #[trigger] more_kept[j] == kept[j],
        copied.len() <= more_copied.len(),
        forall|j: int| 0 <= j < copied.len() ==> #[trigger] more_copied[j] == copied[j],
    ensures
        taken_on(known, more_kept, more_copied, n),
{
    if stays(known, n) {
        let j = choose|j: int|
            0 <= j < kept.len() && (#[trigger] kept[j])@ == carried(known.keys)[n].0;
        assert(more_kept[j]@ == carried(known.keys)[n].0);
    } else {
        let j = choose|j: int| 0 <= j < copied.len() && copied[j] == n;
        assert(more_copied[j] == n);
    }
}

/// What is appended for the keys of a `group`.
pub proof fn lemma_carried_group(names: Names, of: Hunting, known: Knows, more: Seq<(String, Term)>)
    requires
        known.keys matches Ordering::Grouped(keys) && more.len() == keys.len(),
        forall|n: int|
            0 <= n < more.len() ==> (#[trigger] more[n]).0@ == nth_name("$keep"@, n as nat)
                && holds_key(names, of, known, more[n].1, n),
    ensures
        carried_into(names, of, known, more, Seq::<String>::empty()),
{
    let keys = carried(known.keys);
    let none = Seq::<String>::empty();
    assert forall|i: int| 0 <= i < more.len() implies copies_key(
        names,
        of,
        known,
        #[trigger] more[i],
    ) by {
        assert(keys[i].0 == more[i].0@);
        assert(holds_key(names, of, known, more[i].1, i));
        assert(!stays(known, i));
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0@ != (
    #[trigger] more[j]).0@ by {
        if more[i].0@ == more[j].0@ {
            lemma_nth_alone("$keep"@, i as nat, j as nat);
        }
    }
    assert forall|k: int| 0 <= k < carried(known.keys).len() implies #[trigger] key_seen(
        names,
        of,
        known,
        more,
        none,
        k,
    ) by {
        assert(more[k].0@ == keys[k].0);
        assert(holds_key(names, of, known, more[k].1, k));
        assert(!stays(known, k));
    }
}

/// What is appended for keys that are columns.
pub proof fn lemma_carried_columns(
    names: Names,
    of: Hunting,
    known: Knows,
    more: Seq<(String, Term)>,
    kept: Seq<String>,
    copied: Seq<int>,
)
    requires
        known.keys is By,
        copied.len() == more.len(),
        forall|m: int|
            #![trigger copied[m]]
            #![trigger more[m]]
            0 <= m < more.len() ==> 0 <= copied[m] < carried(known.keys).len() && !stays(
                known,
                copied[m],
            ) && more[m].0@ == nth_name("$keep"@, copied[m] as nat) && holds_key(
                names,
                of,
                known,
                more[m].1,
                copied[m],
            ),
        forall|a: int, b: int|
            0 <= a < b < more.len() ==> #[trigger] copied[a] < #[trigger] copied[b],
        forall|j: int| 0 <= j < kept.len() ==> keeps_key(known, #[trigger] kept[j]),
        forall|n: int|
            0 <= n < carried(known.keys).len() ==> #[trigger] taken_on(known, kept, copied, n),
    ensures
        carried_into(names, of, known, more, kept),
{
    let keys = carried(known.keys);
    assert forall|i: int| 0 <= i < more.len() implies copies_key(
        names,
        of,
        known,
        #[trigger] more[i],
    ) by {
        let k = copied[i];
        assert(keys[k].0 == more[i].0@);
        assert(!stays(known, k));
        assert(holds_key(names, of, known, more[i].1, k));
    }
    assert forall|i: int, j: int| 0 <= i < j < more.len() implies (#[trigger] more[i]).0@ != (
    #[trigger] more[j]).0@ by {
        assert(copied[i] < copied[j]);
        if more[i].0@ == more[j].0@ {
            lemma_nth_alone("$keep"@, copied[i] as nat, copied[j] as nat);
        }
    }
    assert forall|k: int| 0 <= k < carried(known.keys).len() implies #[trigger] key_seen(
        names,
        of,
        known,
        more,
        kept,
        k,
    ) by {
        assert(taken_on(known, kept, copied, k));
        if !stays(known, k) {
            let i = choose|i: int| 0 <= i < copied.len() && copied[i] == k;
            assert(more[i].0@ == keys[k].0);
            assert(holds_key(names, of, known, more[i].1, k));
        }
    }
}

// ---- `limit`
/// A table is the first rows of another, in its order, as a `keep` leaves them.
pub open spec fn firsts(of: Hunting, known: Knows, n: nat) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        first_rows(
            flow_of(hunted(ground(w), of), known, rows),
            n,
            flow_of(hunted(ground(w), of), known, out),
        )
}

/// Whether an order of the rows of a table goes by what they stand by.
pub open spec fn turned_so(s: Hunted, k: Knows, rows: Tuples, turn: Seq<int>) -> bool {
    &&& is_order(turn, rows.len())
    &&& is_sorted(rows, turn, ways_of(s, k), |row: Record| rank_of(s, k, row))
}

/// Whether `out` is the first `n` rows of a table in such an order, as they are.
pub open spec fn takes_first(s: Hunted, k: Knows, rows: Tuples, n: nat, out: Tuples) -> bool {
    exists|turn: Seq<int>| #[trigger] turned_so(s, k, rows, turn) && out == first_in(rows, turn, n)
}

/// The same of what a plan gives.
pub open spec fn firsts_as_they_are(of: Hunting, k: Knows, n: nat) -> spec_fn(
    World,
    Seq<Value>,
    Tuples,
    Tuples,
) -> bool {
    |w: World, found: Seq<Value>, rows: Tuples, out: Tuples|
        takes_first(hunted(ground(w), of), k, rows, n, out)
}

/// A `keep` with no keys keeps those rows as they are.
#[verifier::spinoff_prover]
pub proof fn lemma_keep_as_they_are(
    j: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    k: Knows,
    count: formal::Json,
    n: nat,
    order: Order,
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
            form::count(count) == Some(c) ==> c == means::Choice::Set(n),
        orders(order, names, of, k),
    ensures
        makes(j, from, names, terms, firsts_as_they_are(of, k, n)),
{
    reveal(makes);
    assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
        carries(w, names) && super::flows::plain(at) && says_plan(j, p) && super::flows::found_at(
            w,
            terms,
            found,
        ) implies #[trigger] made_at(w, p, at, from, found, firsts_as_they_are(of, k, n)) by {
        lemma_keeps_first(j, from, names, of, k, count, n, order, w, p, at);
        let input = *p->Keep_input;
        assert(says_plan(from, input) && super::flows::plain(at.part(0)) && gives_table(
            w,
            input,
            at.part(0),
        ) == gives_table(w, input, at.part(0)));
    }
}

/// A `keep` with no keys, in the order of a table, keeps its first rows.
#[verifier::spinoff_prover]
pub proof fn lemma_keep_first(
    j: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    k: Knows,
    count: formal::Json,
    n: nat,
    order: Order,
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
            form::count(count) == Some(c) ==> c == means::Choice::Set(n),
        orders(order, names, of, k),
    ensures
        forall|terms: Seq<Term>| #[trigger] makes(j, from, names, terms, firsts(of, k, n)),
{
    assert forall|terms: Seq<Term>| #[trigger] makes(j, from, names, terms, firsts(of, k, n)) by {
        reveal(makes);
        assert forall|w: World, p: means::Plan, at: Scope, found: Seq<Value>|
            carries(w, names) && super::flows::plain(at) && says_plan(j, p)
                && super::flows::found_at(w, terms, found) implies #[trigger] made_at(
            w,
            p,
            at,
            from,
            found,
            firsts(of, k, n),
        ) by {
            lemma_keeps_first(j, from, names, of, k, count, n, order, w, p, at);
            let input = *p->Keep_input;
            assert(says_plan(from, input) && super::flows::plain(at.part(0)) && gives_table(
                w,
                input,
                at.part(0),
            ) == gives_table(w, input, at.part(0)));
        }
    }
}

/// The same of one plan.
#[verifier::spinoff_prover]
proof fn lemma_keeps_first(
    j: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    k: Knows,
    count: formal::Json,
    n: nat,
    order: Order,
    w: World,
    p: means::Plan,
    at: Scope,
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
            form::count(count) == Some(c) ==> c == means::Choice::Set(n),
        orders(order, names, of, k),
        carries(w, names),
        says_plan(j, p),
    ensures
        p matches means::Plan::Keep { input, .. } && says_plan(from, *input) && (gives_table(
            w,
            *input,
            at.part(0),
        ) matches Ok(rows) ==> (gives_table(w, p, at) matches Ok(out) && first_rows(
            flow_of(hunted(ground(w), of), k, rows),
            n,
            flow_of(hunted(ground(w), of), k, out),
        ) && takes_first(hunted(ground(w), of), k, rows, n, out))),
{
    spelled!("node" "input" "n" "per" "order" "ties" "past" "missing_key" "list_key" "keep");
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
    if let means::Plan::Keep { input, n: most, per, order: by, ties, past } = p {
        assert(per.terms.len() == 0);
        assert(most == means::Choice::Set(n));
        assert(says_order(order.formal(), by));
        let ks = by->Set_0;
        let s = hunted(ground(w), of);
        assert(directions(w.env, ks) == ways_of(s, k));
        lemma_order(order, by);
        let values = |row: Record| rank_of(s, k, row);
        let good = |row: Record| true;
        assert forall|here: Scope, i: int|
            within(here, at) && good(here.row) && 0 <= i < ks.len() implies #[trigger] gives(
            w,
            ks[i].by,
            here,
            values(here.row)[i],
        ) by {
            lemma_order_key(order.0@[i], ks[i]);
            assert(worth(w, order.0@[i].0, here, rank_of(s, k, here.row)[i]));
        }
        lemma_keep_sorted_on(w, p, at, values, good);
        if let Ok(rows) = gives_table(w, *input, at.part(0)) {
            let out = gives_table(w, p, at)->Ok_0;
            let turn = choose|turn: Seq<int>| #[trigger]
                is_order(turn, rows.len()) && is_sorted(rows, turn, directions(w.env, ks), values)
                    && out == first_in(rows, turn, taken(w.env, most));
            let (f, g) = (flow_of(s, k, rows), flow_of(s, k, out));
            assert(in_turn(f, turn)) by {
                assert forall|a: int, b: int| 0 <= a < b < turn.len() implies !(#[trigger] stands(
                    f.ways,
                    keys_of(f.rows[turn[a]].rank),
                    keys_of(f.rows[turn[b]].rank),
                    f.ways.len(),
                ) is After) by {
                    let (x, y) = (turn[a], turn[b]);
                    assert(0 <= x < rows.len() && 0 <= y < rows.len());
                    assert(keys_of(f.rows[x].rank) =~= as_keys(values(rows[x].row)));
                    assert(keys_of(f.rows[y].rank) =~= as_keys(values(rows[y].row)));
                }
            }
            assert(same_rows(g.rows, super::meaning::taken(f.rows, turn, n)));
            assert(turned_so(s, k, rows, turn));
        }
    }
}

/// The first rows of the first rows are the first, where they are no more of them: "a `limit`
/// after a `limit` in the same order is one".
pub proof fn lemma_first_of_first(a: Flow, b: Flow, c: Flow, n: nat, m: nat)
    requires
        first_rows(a, n, b),
        first_rows(b, m, c),
        m <= n,
    ensures
        first_rows(a, m, c),
{
    let one = choose|turn: Seq<int>| #[trigger]
        in_turn(a, turn) && b == (Flow { rows: b.rows, ..a }) && same_rows(
            b.rows,
            super::meaning::taken(a.rows, turn, n),
        );
    let two = choose|turn: Seq<int>| #[trigger]
        in_turn(b, turn) && c == (Flow { rows: c.rows, ..b }) && same_rows(
            c.rows,
            super::meaning::taken(b.rows, turn, m),
        );
    let (all, some) = (a.rows.len(), b.rows.len());
    let turn = Seq::new(
        all,
        |i: int|
            if i < some {
                one[two[i]]
            } else {
                one[i]
            },
    );
    assert(some <= all);
    assert(is_order(turn, all)) by {
        assert forall|i: int| 0 <= i < all implies 0 <= #[trigger] turn[i] < all by {
            if i < some {
                assert(0 <= two[i] < some);
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < all implies #[trigger] turn[i]
            != #[trigger] turn[j] by {
            let x = if i < some {
                two[i]
            } else {
                i
            };
            let y = if j < some {
                two[j]
            } else {
                j
            };
            if i < some {
                assert(0 <= two[i] < some);
            }
            if j < some {
                assert(0 <= two[j] < some);
                assert(two[i] != two[j]);
            }
            assert(x != y);
            if x < y {
                assert(one[x] != one[y]);
            } else {
                assert(one[y] != one[x]);
            }
        }
    }
    assert(in_turn(a, turn)) by {
        assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(#[trigger] stands(
            a.ways,
            keys_of(a.rows[turn[i]].rank),
            keys_of(a.rows[turn[j]].rank),
            a.ways.len(),
        ) is After) by {
            if j < some {
                assert(0 <= two[i] < some && 0 <= two[j] < some);
                assert(b.rows[two[i]].rank == a.rows[one[two[i]]].rank);
                assert(b.rows[two[j]].rank == a.rows[one[two[j]]].rank);
                assert(!(stands(
                    b.ways,
                    keys_of(b.rows[two[i]].rank),
                    keys_of(b.rows[two[j]].rank),
                    b.ways.len(),
                ) is After));
            } else {
                let x = if i < some {
                    two[i]
                } else {
                    i
                };
                if i < some {
                    assert(0 <= two[i] < some);
                }
                assert(x < j);
                assert(!(stands(
                    a.ways,
                    keys_of(a.rows[one[x]].rank),
                    keys_of(a.rows[one[j]].rank),
                    a.ways.len(),
                ) is After));
            }
        }
    }
    let kept = super::meaning::taken(a.rows, turn, m);
    assert(c.rows.len() == kept.len());
    assert forall|i: int| 0 <= i < c.rows.len() implies same_cols(
        (#[trigger] c.rows[i]).cols,
        kept[i].cols,
    ) && c.rows[i].rank == kept[i].rank by {
        assert(i < some);
        assert(0 <= two[i] < some);
        assert(same_cols(c.rows[i].cols, b.rows[two[i]].cols));
        assert(same_cols(b.rows[two[i]].cols, a.rows[one[two[i]]].cols));
    }
    assert(same_rows(c.rows, kept));
}

/// A `keep` of no more rows after one leaves the table that one `keep` of them does.
pub proof fn lemma_kept_again(
    r: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    k: Knows,
    n: nat,
    m: nat,
)
    requires
        makes(mid, from, names, terms, firsts(of, k, n)),
        makes(r, mid, names, terms, firsts(of, k, m)),
        m <= n,
    ensures
        makes(r, from, names, terms, firsts(of, k, m)),
{
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] firsts(of, k, n)(w, found, rows, some) && #[trigger] firsts(
            of,
            k,
            m,
        )(w, found, some, out) implies firsts(of, k, m)(w, found, rows, out) by {
        let s = hunted(ground(w), of);
        lemma_first_of_first(flow_of(s, k, rows), flow_of(s, k, some), flow_of(s, k, out), n, m);
    }
    lemma_then(r, mid, from, names, terms, firsts(of, k, n), firsts(of, k, m), firsts(of, k, m));
}

/// The order written as columns, and then the first rows of it: what `limit` makes of a table.
pub proof fn lemma_limit(
    r: formal::Json,
    mid: formal::Json,
    from: formal::Json,
    names: Names,
    terms: Seq<Term>,
    of: Hunting,
    k: Knows,
    l: Knows,
    number: Option<u32>,
    m: nat,
)
    requires
        makes(mid, from, names, terms, puts_beside(of, k, l)),
        makes(r, mid, names, terms, firsts(of, l, m)),
        m == (if !of.nolimit && (number matches Some(n) && n > 100_000) {
            100_000nat
        } else {
            match number {
                Some(n) => n as nat,
                None => 10,
            }
        }),
    ensures
        makes(
            r,
            from,
            names,
            terms,
            does_so(of, Does::Limit(number), k, after_knows(l, Does::Limit(number))),
        ),
{
    let after = after_knows(l, Does::Limit(number));
    let does = does_so(of, Does::Limit(number), k, after);
    assert forall|w: World, found: Seq<Value>, rows: Tuples, some: Tuples, out: Tuples|
        carries(w, names) && #[trigger] puts_beside(of, k, l)(w, found, rows, some)
            && #[trigger] firsts(of, l, m)(w, found, some, out) implies does(
        w,
        found,
        rows,
        out,
    ) by {
        let s = hunted(ground(w), of);
        let (a, b, c) = (flow_of(s, k, rows), flow_of(s, l, some), flow_of(s, l, out));
        let d = flow_of(s, after, out);
        assert(beside(s, k, l, rows, some));
        assert(ways_of(s, after) =~= ways_of(s, l));
        assert(d.rows =~= c.rows) by {
            assert forall|i: int| 0 <= i < c.rows.len() implies #[trigger] d.rows[i]
                == c.rows[i] by {
                assert(rank_of(s, after, out[i].row) =~= rank_of(s, l, out[i].row));
            }
        }
        let turn = choose|turn: Seq<int>| #[trigger]
            in_turn(b, turn) && c == (Flow { rows: c.rows, ..b }) && same_rows(
                c.rows,
                super::meaning::taken(b.rows, turn, m),
            );
        assert(b == (Flow { rows: b.rows, ..a }));
        assert(in_turn(a, turn)) by {
            assert forall|i: int, j: int| 0 <= i < j < turn.len() implies !(#[trigger] stands(
                a.ways,
                keys_of(a.rows[turn[i]].rank),
                keys_of(a.rows[turn[j]].rank),
                a.ways.len(),
            ) is After) by {
                assert(0 <= turn[i] < b.rows.len() && 0 <= turn[j] < b.rows.len());
                assert(b.rows[turn[i]].rank == a.rows[turn[i]].rank);
                assert(b.rows[turn[j]].rank == a.rows[turn[j]].rank);
                assert(!(stands(
                    b.ways,
                    keys_of(b.rows[turn[i]].rank),
                    keys_of(b.rows[turn[j]].rank),
                    b.ways.len(),
                ) is After));
            }
        }
        let wide = Flow { events: a.events, ..d };
        let kept = super::meaning::taken(a.rows, turn, m);
        assert forall|i: int| 0 <= i < d.rows.len() implies same_cols(
            (#[trigger] d.rows[i]).cols,
            kept[i].cols,
        ) && d.rows[i].rank == kept[i].rank by {
            let x = turn[i];
            assert(0 <= x < b.rows.len());
            assert(same_cols(c.rows[i].cols, b.rows[x].cols));
            assert(b.rows[x].rank == a.rows[x].rank);
            assert forall|name: Text| seen(name) implies #[trigger] value_at(d.rows[i].cols, name)
                == value_at(a.rows[x].cols, name) by {
                assert(!is_ours(name));
                assert(value_at(some[x].row, name) == value_at(rows[x].row, name));
                assert(value_at(c.rows[i].cols, name) == value_at(b.rows[x].cols, name));
            }
        }
        assert(same_rows(wide.rows, kept));
        assert(in_turn(a, turn) && wide == (Flow { rows: wide.rows, ..a }));
        assert(first_rows(a, m, wide));
    }
    lemma_then(r, mid, from, names, terms, puts_beside(of, k, l), firsts(of, l, m), does);
}

/// A count that the query states is read as that count.
pub proof fn lemma_count_stated(n: u32, count: formal::Json)
    requires
        count == n.formal(),
    ensures
        forall|c: means::Choice<nat>| #[trigger]
            form::count(count) == Some(c) ==> c == means::Choice::Set(n as nat),
{
    assert forall|c: means::Choice<nat>| #[trigger] form::count(count) == Some(c) implies c
        == means::Choice::Set(n as nat) by {
        crate::made::nodes::lemma_count(n, c);
    }
}

/// So is one that somebody else set.
pub proof fn lemma_count_set(n: u32, who: From, count: formal::Json)
    requires
        count == formal::Json::Object(seq![("value"@, n.formal()), ("from"@, who.formal())]),
    ensures
        forall|c: means::Choice<nat>| #[trigger]
            form::count(count) == Some(c) ==> c == means::Choice::Set(n as nat),
{
    assert(count == by_whom(n.formal(), who));
    assert forall|c: means::Choice<nat>| #[trigger] form::count(count) == Some(c) implies c
        == means::Choice::Set(n as nat) by {
        crate::made::nodes::lemma_count(n, c);
        assert(form::count(by_whom(n.formal(), who)) == Some(c));
    }
}

/// A `keep` that `Plan::keep` makes with no keys, in the order of a table.
pub proof fn lemma_kept_in_order(
    j: formal::Json,
    from: formal::Json,
    names: Names,
    of: Hunting,
    k: Knows,
    count: formal::Json,
    n: nat,
    order: Order,
)
    requires
        is_node(
            j,
            "keep"@,
            seq![("input"@, from), ("n"@, count), ("per"@, each(Seq::<Term>::empty()))]
                + Seq::empty() + seq![("order"@, order.formal())],
        ),
        forall|c: means::Choice<nat>| #[trigger]
            form::count(count) == Some(c) ==> c == means::Choice::Set(n),
        orders(order, names, of, k),
    ensures
        forall|terms: Seq<Term>| #[trigger] makes(j, from, names, terms, firsts(of, k, n)),
{
    assert(seq![("input"@, from), ("n"@, count), ("per"@, each(Seq::<Term>::empty()))]
        + Seq::empty() + seq![("order"@, order.formal())] =~= seq![
        ("input"@, from),
        ("n"@, count),
        ("per"@, each(Seq::<Term>::empty())),
        ("order"@, order.formal()),
    ]);
    lemma_keep_first(j, from, names, of, k, count, n, order);
}

// ---- The names that are set
/// Whether one of some names is this.
pub open spec fn named(names: Seq<String>, t: Text) -> bool {
    exists|k: int| 0 <= k < names.len() && (#[trigger] names[k])@ == t
}

/// The set of the names that are set has those.
pub proof fn lemma_named(names: Seq<String>, t: Text)
    ensures
        names.map_values(|n: String| n@).to_set().contains(t) <==> named(names, t),
        named(names, t) <==> exists|k: int| 0 <= k < names.len() && (#[trigger] names[k])@ == t,
{
    let all = names.map_values(|n: String| n@);
    if named(names, t) {
        let k = choose|k: int| 0 <= k < names.len() && (#[trigger] names[k])@ == t;
        assert(all[k] == t);
    }
    if all.to_set().contains(t) {
        let k = choose|k: int| 0 <= k < all.len() && all[k] == t;
        assert(names[k]@ == t);
    }
}

/// One name more is set, where it was not.
pub proof fn lemma_defined(
    before: Seq<String>,
    after: Seq<String>,
    first: Seq<String>,
    given: Seq<String>,
    done: int,
)
    requires
        0 <= done < given.len(),
        forall|t: Text| #[trigger]
            named(before, t) <==> named(first, t) || named(given.take(done), t),
        after == before && named(before, given[done]@) || after == before.push(given[done]),
    ensures
        forall|t: Text| #[trigger]
            named(after, t) <==> named(first, t) || named(given.take(done + 1), t),
{
    let more = given.take(done + 1);
    assert(more =~= given.take(done).push(given[done]));
    assert forall|t: Text| #[trigger] named(after, t) <==> named(first, t) || named(more, t) by {
        lemma_pushed(given.take(done), given[done], t);
        if after != before {
            lemma_pushed(before, given[done], t);
        }
        assert(named(before, t) <==> named(first, t) || named(given.take(done), t));
    }
}

/// The names with one more are those and it.
proof fn lemma_pushed(names: Seq<String>, one: String, t: Text)
    ensures
        named(names.push(one), t) <==> named(names, t) || one@ == t,
{
    let all = names.push(one);
    if named(names, t) {
        let k = choose|k: int| 0 <= k < names.len() && (#[trigger] names[k])@ == t;
        assert(all[k]@ == t);
    }
    if one@ == t {
        assert(all[names.len() as int]@ == t);
    }
    if named(all, t) {
        let k = choose|k: int| 0 <= k < all.len() && (#[trigger] all[k])@ == t;
        if k < names.len() {
            assert(names[k]@ == t);
        }
    }
}

/// So the set of them is the union.
pub proof fn lemma_union(after: Seq<String>, first: Seq<String>, given: Seq<String>)
    requires
        forall|t: Text| #[trigger] named(after, t) <==> named(first, t) || named(given, t),
    ensures
        after.map_values(|n: String| n@).to_set() == first.map_values(
            |n: String| n@,
        ).to_set().union(given.map_values(|n: String| n@).to_set()),
{
    let (a, b) = (
        after.map_values(|n: String| n@).to_set(),
        first.map_values(|n: String| n@).to_set(),
    );
    let c = given.map_values(|n: String| n@).to_set();
    assert forall|t: Text| a.contains(t) <==> b.union(c).contains(t) by {
        lemma_named(after, t);
        lemma_named(first, t);
        lemma_named(given, t);
    }
    assert(a =~= b.union(c));
}

} // verus!
