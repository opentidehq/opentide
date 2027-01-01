//! `tail` and `reverse`: the rows of a table from its end; and the commands that change only what
//! is shown.
//!
//! What is proved: the rows that `tail_command` and `reverse_command` allow, where the table
//! before them runs in an order that is known, of few enough keys ([`turns`]). The order turned
//! round has two keys for each one ([`turned_round`]): whether the row has it, since what lacks a
//! key comes last in an order and first from its end; and the key the other way.
//!
//! Of the commands that change only what is shown ([`tells_unread`]) the table stays as it was.
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Scope, Table as Tuples, is_order};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::keys::as_keys;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, pred, term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::{lemma_bool, lemma_pred};
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Key, Order, Record, Text, Value, column, one, turned};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::MissingKey;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::Lowering;
use super::Made;
#[cfg(verus_keep_ghost)]
use super::cells::is_plain_row;
#[cfg(verus_keep_ghost)]
use super::firsts::{counts, keeps, lemma_first_told, upto};
#[cfg(verus_keep_ghost)]
use super::flows::{
    as_told, asks_of, cols_of, flow_in, flowing, flows, keys_known, lemma_goes_on_itself,
    lemma_wider_flow, may_run, names, names_field, order_known, ways,
};
#[cfg(verus_keep_ghost)]
use super::headed::told_cut;
use super::headed::{cut_of, limited};
#[cfg(verus_keep_ghost)]
use super::held::{Whole, is_flat};
#[cfg(verus_keep_ghost)]
use super::meaning::Layout;
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::{cut_said, how_many, same_rows};
#[cfg(verus_keep_ghost)]
use super::meaning::stages::{Flow, command, shown_only};
#[cfg(verus_keep_ghost)]
use super::plain::Does;
use super::plain::{Cut, Stage};
#[cfg(verus_keep_ghost)]
use super::staged::{given, reached, stage_said};
#[cfg(verus_keep_ghost)]
use super::stopped::carries;
use super::table::{Running, Table};
#[cfg(verus_keep_ghost)]
use super::table::{keys_of, runs_by};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Keys, Predicate, Term};
#[cfg(verus_keep_ghost)]
use crate::made::nodes::is_node;
#[cfg(verus_keep_ghost)]
use crate::made::{lemma_one, lemma_read, put_in, says, says_term};
use crate::profile::Profile;
#[cfg(verus_keep_ghost)]
use crate::told::arranged::{arranged, lemma_stands_order};
#[cfg(verus_keep_ghost)]
use crate::told::plans::{Ground, Names, ground, has_plans, lemma_table_less, table_of};
#[cfg(verus_keep_ghost)]
use crate::told::rows::{is_sorted, stands};
#[cfg(verus_keep_ghost)]
use crate::told::{alike, gives, worth};

/// The most keys of an order that is turned round. Each time doubles them.
#[verus_verify]
const MOST_KEYS: usize = 16;

verus! {

/// Whether an order is one that `tail` and `reverse` turn round.
pub(in crate::spl) open spec fn turns(order: Running) -> bool {
    order matches Running::By(keys) && keys@.len() <= 16
}

/// The keys of an order that has some.
spec fn the_keys(order: Running) -> Vec<(Term, bool)> {
    match order {
        Running::By(keys) => keys,
        Running::Unknown => arbitrary(),
    }
}

// ---- Whether a row has a key
/// Whether a term says of another whether it has a value, and reads the same columns.
pub(in crate::spl) open spec fn flags(r: Term, of: Term) -> bool {
    &&& forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, of, at, v) ==> worth(w, r, at, Value::Bool(!(v is Missing)))
    &&& forall|name: Text| #[trigger]
        names_field(of.formal(), name) ==> names_field(r.formal(), name)
}

/// A member of an object names what it does.
proof fn lemma_member_names(j: formal::Json, key: Text, name: Text)
    requires
        get(j, key) is Some,
        names_field(get(j, key)->0, name),
    ensures
        names_field(j, name),
{
    let of = j->Object_0;
    lemma_member_at(of, key);
    let i = choose|i: int| 0 <= i < of.len() && #[trigger] of[i] == (key, member(of, key)->0);
    assert(names_field(of[i].1, name));
}

/// What is found under a name stands somewhere.
proof fn lemma_member_at(of: Seq<(Text, formal::Json)>, key: Text)
    requires
        member(of, key) is Some,
    ensures
        exists|i: int| 0 <= i < of.len() && #[trigger] of[i] == (key, member(of, key)->0),
    decreases of.len(),
{
    if of.last().0 != key {
        lemma_member_at(of.drop_last(), key);
        let i = choose|i: int|
            0 <= i < of.len() - 1 && #[trigger] of.drop_last()[i] == (
                key,
                member(of.drop_last(), key)->0,
            );
        assert(of[i] == (key, member(of, key)->0));
    } else {
        assert(of[of.len() - 1] == (key, member(of, key)->0));
    }
}

/// `present` with a list of nothing as a value.
proof fn lemma_present_even_empty(of: formal::Json, j: formal::Json, p: means::Predicate)
    requires
        put_in(crate::made::one("present"@, of), "empty_list"@, formal::Json::Bool(true), j),
        says(j, p),
    ensures
        p matches means::Predicate::Present(x, empty) && says_term(of, x) && empty
            == means::Choice::Set(true),
{
    reveal_strlit("all");
    reveal_strlit("any");
    reveal_strlit("not");
    reveal_strlit("settle");
    reveal_strlit("lit");
    reveal_strlit("present");
    reveal_strlit("empty_list");
    let base = crate::made::one("present"@, of);
    let deep = lemma_read(j, p);
    lemma_one("present"@, of);
    opentide_semantics::defaults::lemma_bool(true);
    assert(get(j, "all"@) == get(base, "all"@));
    assert(get(j, "any"@) == get(base, "any"@));
    assert(get(j, "not"@) == get(base, "not"@));
    assert(get(j, "settle"@) == get(base, "settle"@));
    assert(get(j, "lit"@) == get(base, "lit"@));
    assert(get(j, "present"@) == get(base, "present"@));
    reveal(opentide_semantics::form::predicate_form);
    reveal(says_term);
}

/// It is true or false, as a term.
proof fn lemma_present_gives(w: World, x: means::Term, at: Scope, v: Value)
    requires
        gives(w, x, at, v),
    ensures
        gives(
            w,
            means::Term::Bool(Box::new(means::Predicate::Present(x, means::Choice::Set(true)))),
            at,
            Value::Bool(!(v is Missing)),
        ),
{
    reveal(gives);
    let p = means::Predicate::Present(x, means::Choice::Set(true));
    let y = means::Term::Bool(Box::new(p));
    assert forall|here: Scope| #[trigger] alike(here, at) implies (term(w, y, here) matches Ok(u)
        && u == Value::Bool(!(v is Missing))) by {
        lemma_bool(w, Box::new(p), here);
        lemma_pred(w, p, here);
    }
}

} // verus!

/// Whether a term has a value.
#[verus_spec(r => ensures flags(r, *of))]
fn has(of: &Term) -> Term {
    let again = of.again();
    proof_decl! { let ghost own = again; }
    let bare = Predicate::present(again);
    proof_decl! { let ghost base = bare.formal(); }
    let some = bare.with("empty_list", true);
    proof_decl! { let ghost there = some; }
    let r = Term::bool(some);
    proof! {
        let j = there.formal();
        assert(put_in(base, "empty_list"@, formal::Json::Bool(true), j));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies worth(w, r, at, Value::Bool(!(v is Missing))) by {
            assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(w, y, at, Value::Bool(!(v is Missing))) by {
                let p = *y->Bool_0;
                lemma_present_even_empty(of.formal(), j, p);
                let x = p->Present_0;
                lemma_present_gives(w, x, at, v);
            }
        }
        assert forall|name: Text| #[trigger] names_field(of.formal(), name) implies names_field(r.formal(), name) by {
            reveal_strlit("present");
            reveal_strlit("empty_list");
            lemma_one("present"@, of.formal());
            assert(get(j, "present"@) == get(base, "present"@));
            lemma_member_names(j, "present"@, name);
            lemma_one("bool"@, j);
            lemma_member_names(r.formal(), "bool"@, name);
        }
    }
    r
}

verus! {

// ---- The order turned round
/// Whether some keys are others turned round.
pub(in crate::spl) open spec fn is_turned(keys: Seq<(Term, bool)>, r: Seq<(Term, bool)>) -> bool {
    &&& r.len() == 2 * keys.len()
    &&& forall|i: int| 0 <= i < keys.len() ==> turned_at(keys[i], #[trigger] r[2 * i], r[2 * i + 1])
}

/// Whether two keys are one turned round.
pub(in crate::spl) open spec fn turned_at(
    key: (Term, bool),
    there: (Term, bool),
    other: (Term, bool),
) -> bool {
    &&& flags(there.0, key.0)
    &&& !there.1
    &&& other.0.formal() == key.0.formal()
    &&& other.1 == !key.1
}

/// The values of the keys turned round.
pub(in crate::spl) open spec fn turned_values(of: Seq<Value>) -> Seq<Value> {
    Seq::new(
        2 * of.len(),
        |j: int|
            if j % 2 == 0 {
                Value::Bool(!(of[j / 2] is Missing))
            } else {
                of[j / 2]
            },
    )
}

/// The same of every row.
pub(in crate::spl) open spec fn all_turned(
    values: spec_fn(Ground, Record) -> Seq<Value>,
) -> spec_fn(Ground, Record) -> Seq<Value> {
    |g: Ground, row: Record| turned_values(values(g, row))
}

/// The keys turned round have these values.
#[verifier::spinoff_prover]
proof fn lemma_turned_known(
    of: Names,
    keys: Seq<(Term, bool)>,
    r: Seq<(Term, bool)>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
)
    requires
        keys_known(of, keys, values),
        is_turned(keys, r),
    ensures
        keys_known(of, r, all_turned(values)),
{
    let next = all_turned(values);
    assert forall|g: Ground, row: Record| (#[trigger] next(g, row)).len() == r.len() by {
        assert(values(g, row).len() == keys.len());
    }
    assert forall|w: World, here: Scope, k: int|
        has_plans(w, of) && is_plain_row(here.row) && 0 <= k < r.len() implies #[trigger] worth(
        w,
        r[k].0,
        here,
        next(ground(w), here.row)[k],
    ) by {
        let i = k / 2;
        assert(turned_at(keys[i], r[2 * i], r[2 * i + 1]));
        assert(values(ground(w), here.row).len() == keys.len());
        assert(worth(w, keys[i].0, here, values(ground(w), here.row)[i]));
        assert(k == 2 * i || k == 2 * i + 1);
    }
    assert forall|g: Ground, row: Record, k: int|
        is_plain_row(row) && 0 <= k < r.len() implies is_flat(#[trigger] next(g, row)[k]) && one(
        next(g, row)[k],
    ) == next(g, row)[k] by {
        let i = k / 2;
        assert(values(g, row).len() == keys.len());
        let v = values(g, row)[i];
        assert(is_flat(v) && one(v) == v);
        let b = Value::Bool(!(v is Missing));
        assert(opentide_semantics::value::listed(b) =~= seq![b]);
    }
    assert forall|g: Ground, a: Record, b: Record, k: int|
        #![trigger next(g, a)[k], next(g, b)[k]]
        is_plain_row(a) && is_plain_row(b) && 0 <= k < r.len() && (forall|name: Text|
            names_field(r[k].0.formal(), name) ==> #[trigger] column(Value::Map(a), name) == column(
                Value::Map(b),
                name,
            )) implies next(g, a)[k] == next(g, b)[k] by {
        let i = k / 2;
        assert(turned_at(keys[i], r[2 * i], r[2 * i + 1]));
        assert(k == 2 * i || k == 2 * i + 1);
        assert(values(g, a).len() == keys.len() && values(g, b).len() == keys.len());
        assert forall|name: Text| names_field(keys[i].0.formal(), name) implies #[trigger] column(
            Value::Map(a),
            name,
        ) == column(Value::Map(b), name) by {
            assert(names_field(r[k].0.formal(), name));
        }
        assert(values(g, a)[i] == values(g, b)[i]);
    }
}

/// How two rows stand by the keys turned round is the other way round.
proof fn lemma_turned_stands(
    keys: Seq<(Term, bool)>,
    r: Seq<(Term, bool)>,
    a: Seq<Value>,
    b: Seq<Value>,
    n: nat,
)
    requires
        is_turned(keys, r),
        a.len() == keys.len(),
        b.len() == keys.len(),
        n <= keys.len(),
        forall|i: int| 0 <= i < keys.len() ==> one(#[trigger] a[i]) == a[i] && one(b[i]) == b[i],
    ensures
        stands(ways(r), as_keys(turned_values(a)), as_keys(turned_values(b)), (2 * n) as nat)
            == turned(stands(ways(keys), as_keys(a), as_keys(b), n)),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        lemma_turned_stands(keys, r, a, b, i as nat);
        assert(turned_at(keys[i], r[2 * i], r[2 * i + 1]));
        let (x, y) = (as_keys(turned_values(a)), as_keys(turned_values(b)));
        assert(x[2 * i] == Key::Bool(!(a[i] is Missing)));
        assert(y[2 * i] == Key::Bool(!(b[i] is Missing)));
        assert(x[2 * i + 1] == as_keys(a)[i] && y[2 * i + 1] == as_keys(b)[i]);
        lemma_no_key(a[i]);
        lemma_no_key(b[i]);
        reveal_with_fuel(stands, 3);
        let by = ways(r);
        assert(by[2 * i].0 is Asc && by[2 * i].1 is Last);
        assert(by[2 * i + 1].1 is Last && (by[2 * i + 1].0 is Desc <==> !keys[i].1));
        assert(stands(by, x, y, (2 * n) as nat) == opentide_semantics::value::then(
            stands(by, x, y, (2 * i + 1) as nat),
            stands_here(by, x, y, 2 * i + 1),
        ));
        assert(stands(by, x, y, (2 * i + 1) as nat) == opentide_semantics::value::then(
            stands(by, x, y, (2 * i) as nat),
            stands_here(by, x, y, 2 * i),
        ));
        assert(stands(ways(keys), as_keys(a), as_keys(b), n) == opentide_semantics::value::then(
            stands(ways(keys), as_keys(a), as_keys(b), i as nat),
            stands_here(ways(keys), as_keys(a), as_keys(b), i),
        ));
    }
}

/// How two rows stand by one part of an order.
spec fn stands_here(
    by: Seq<(opentide_semantics::words::Dir, opentide_semantics::words::Place)>,
    a: Seq<Key>,
    b: Seq<Key>,
    i: int,
) -> Order {
    match (a[i] is Missing, b[i] is Missing) {
        (true, true) => Order::Tied,
        (true, false) => if by[i].1 is First {
            Order::Before
        } else {
            Order::After
        },
        (false, true) => if by[i].1 is First {
            Order::After
        } else {
            Order::Before
        },
        (false, false) => if by[i].0 is Desc {
            turned(opentide_semantics::value::keys(a[i], b[i]))
        } else {
            opentide_semantics::value::keys(a[i], b[i])
        },
    }
}

/// Only what is not there has no key.
proof fn lemma_no_key(v: Value)
    requires
        one(v) == v,
    ensures
        opentide_semantics::value::key(v) is Missing <==> v is Missing,
{
    lemma_never_alone(v);
}

/// A list of one is its one value.
proof fn lemma_never_alone(v: Value)
    ensures
        one(v) is List ==> one(v)->List_0.len() != 1,
    decreases v,
{
    if let Value::List(items) = v {
        if items.len() == 1 {
            lemma_never_alone(items[0]);
        }
    }
}

/// Two rows that stand well in the order turned round stand well the other way in the order.
#[verifier::spinoff_prover]
proof fn lemma_turned_pair(
    keys: Seq<(Term, bool)>,
    r: Seq<(Term, bool)>,
    x: Seq<Value>,
    y: Seq<Value>,
)
    requires
        is_turned(keys, r),
        x.len() == keys.len(),
        y.len() == keys.len(),
        forall|k: int| 0 <= k < keys.len() ==> one(#[trigger] y[k]) == y[k] && one(x[k]) == x[k],
        !(stands(
            ways(r),
            as_keys(turned_values(y)),
            as_keys(turned_values(x)),
            ways(r).len(),
        ) is After),
    ensures
        !(stands(ways(keys), as_keys(x), as_keys(y), ways(keys).len()) is After),
{
    lemma_turned_stands(keys, r, y, x, keys.len());
    lemma_stands_order(ways(keys), as_keys(y), as_keys(x), as_keys(x));
    assert(ways(r).len() == 2 * keys.len());
}

/// Rows in the order turned round are from the end rows in the order.
#[verifier::spinoff_prover]
proof fn lemma_turned_run(
    of: Names,
    g: Ground,
    keys: Vec<(Term, bool)>,
    r: Vec<(Term, bool)>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    rows: Tuples,
    found: Seq<int>,
)
    requires
        keys_known(of, keys@, values),
        is_turned(keys@, r@),
        forall|i: int| 0 <= i < rows.len() ==> is_plain_row((#[trigger] rows[i]).row),
        may_run(g, Running::By(r), all_turned(values), rows, found),
    ensures
        may_run(g, Running::By(keys), values, rows, found.reverse()),
        arranged(rows, found.reverse()).reverse() == arranged(rows, found),
{
    let back = found.reverse();
    let next = all_turned(values);
    let (by, of_row) = (ways(keys@), |row: Record| values(g, row));
    assert(is_order(back, rows.len())) by {
        assert forall|i: int| 0 <= i < rows.len() implies 0 <= #[trigger] back[i] < rows.len() by {
            assert(back[i] == found[found.len() - 1 - i]);
        }
        assert forall|i: int, j: int| 0 <= i < j < back.len() implies #[trigger] back[i]
            != #[trigger] back[j] by {
            assert(back[i] == found[found.len() - 1 - i]);
            assert(back[j] == found[found.len() - 1 - j]);
        }
    }
    assert(is_sorted(rows, back, by, of_row)) by {
        assert forall|i: int, j: int|
            #![trigger back[i], back[j]]
            0 <= i < j < back.len() implies !(stands(
            by,
            as_keys(of_row(rows[back[i]].row)),
            as_keys(of_row(rows[back[j]].row)),
            by.len(),
        ) is After) by {
            let (p, q) = (found.len() - 1 - i, found.len() - 1 - j);
            assert(back[i] == found[p] && back[j] == found[q]);
            assert(q < p);
            assert(0 <= found[p] < rows.len() && 0 <= found[q] < rows.len());
            let (a, b) = (rows[back[i]].row, rows[back[j]].row);
            let (x, y) = (values(g, a), values(g, b));
            assert forall|k: int| 0 <= k < keys@.len() implies one(#[trigger] y[k]) == y[k] && one(
                x[k],
            ) == x[k] by {
                assert(one(values(g, a)[k]) == values(g, a)[k]);
                assert(one(values(g, b)[k]) == values(g, b)[k]);
            }
            assert(next(g, a) == turned_values(x) && next(g, b) == turned_values(y));
            lemma_turned_pair(keys@, r@, x, y);
        }
    }
    assert(arranged(rows, back).reverse() =~= arranged(rows, found));
}

/// The tables of the meaning from their end.
pub(in crate::spl) open spec fn from_end(
    cols: Layout,
    may: spec_fn(Ground, Flow) -> bool,
) -> spec_fn(Ground, Flow) -> bool {
    |g: Ground, f: Flow|
        exists|b: Flow| #[trigger]
            may(g, b) && b.cols == cols && f == (Flow { rows: b.rows.reverse(), cols })
}

/// A plan whose table runs in an order gives it from its end in the order turned round.
#[verifier::spinoff_prover]
proof fn lemma_table_turned(
    all: Names,
    of: Whole,
    cols: Layout,
    j: formal::Json,
    keys: Vec<(Term, bool)>,
    r: Vec<(Term, bool)>,
    values: spec_fn(Ground, Record) -> Seq<Value>,
    may: spec_fn(Ground, Flow) -> bool,
)
    requires
        keys_known(all, keys@, values),
        is_turned(keys@, r@),
        table_of(j, all, as_told(of, cols, Running::By(keys), values, may)),
    ensures
        table_of(
            j,
            all,
            as_told(of, cols, Running::By(r), all_turned(values), from_end(cols, may)),
        ),
{
    let next = all_turned(values);
    let more = from_end(cols, may);
    let (a, b) = (
        as_told(of, cols, Running::By(keys), values, may),
        as_told(of, cols, Running::By(r), next, more),
    );
    assert forall|g: Ground, rows: Tuples| #[trigger] a(g, rows) implies b(g, rows) by {
        assert(flowing(g, of, cols, Running::By(keys), values, may, rows));
        assert forall|i: int| 0 <= i < rows.len() implies is_plain_row(
            (#[trigger] rows[i]).row,
        ) by {
            assert(super::flows::is_row(g, of, cols, rows[i].row));
        }
        assert forall|found: Seq<int>| #[trigger]
            may_run(g, Running::By(r), next, rows, found) implies more(
            g,
            flow_in(cols, rows, found),
        ) by {
            lemma_turned_run(all, g, keys, r, values, rows, found);
            let was = flow_in(cols, rows, found.reverse());
            assert(may(g, was));
            assert(flow_in(cols, rows, found) == (Flow { rows: was.rows.reverse(), cols }));
        }
    }
    lemma_table_less(j, all, a, b);
}

} // verus!

/// Some keys turned round.
#[verus_spec(r => ensures is_turned(keys@, r@))]
fn turned_round(keys: &[(Term, bool)]) -> Vec<(Term, bool)> {
    let mut out: Vec<(Term, bool)> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= keys@.len(),
            out@.len() == 2 * i,
            forall|k: int| 0 <= k < i ==> turned_at(keys@[k], #[trigger] out@[2 * k], out@[2 * k + 1]),
        decreases keys@.len() - i,
    ))]
    while i < keys.len() {
        proof_decl! { let ghost before = out@; }
        let (key, down) = &keys[i];
        out.push((has(key), false));
        out.push((key.again(), !*down));
        proof! {
            assert forall|k: int| 0 <= k < i + 1 implies turned_at(keys@[k], #[trigger] out@[2 * k], out@[2 * k + 1]) by {
                if k < i {
                    assert(out@[2 * k] == before[2 * k] && out@[2 * k + 1] == before[2 * k + 1]);
                }
            }
        }
        i += 1;
    }
    out
}

/// The order of a table from its end; one that nobody says stays so.
#[verus_spec(r =>
    ensures
        turns(*of) ==> (r matches Running::By(next) && is_turned(keys_of(*of), next@)),
)]
pub(super) fn from_its_end(of: &Running) -> Running {
    match of {
        Running::By(keys) if keys.len() <= MOST_KEYS => Running::By(turned_round(keys.as_slice())),
        Running::By(keys) => Running::By(other_way(keys)),
        Running::Unknown => Running::Unknown,
    }
}

/// The keys the other way, with what lacks one last: that is not the order turned round.
// unproved(no-promise): it is not the order turned round, only near it, past the keys doubled.
#[verus_verify(external_body)]
fn other_way(keys: &[(Term, bool)]) -> Vec<(Term, bool)> {
    keys.iter().map(|(t, down)| (t.again(), !*down)).collect()
}

/// `tail`: the first rows from the end, 10 without a number.
#[verus_spec(r =>
    ensures
        match r {
            Ok(to) => (forall|me: Lowering| #[trigger] carries(me, table, me, to)) && forall|me: Lowering, first: bool| #![trigger stage_said(me, table, me, to, *of, first)]
                of.does == Does::Head(*cut) ==> stage_said(me, table, me, to, *of, first),
            Err(from) => from == table && !(of.name@ == "tail"@ && told_cut(*of, *cut)),
        },
)]
pub(super) fn tailed(
    profile: &Profile,
    of: &Stage,
    cut: &Cut,
    table: Table,
) -> Result<Table, Table> {
    if of.name.as_str() != "tail" {
        return Err(table);
    }
    let Some((n, stated)) = cut_of(of, cut) else {
        return Err(table);
    };
    proof_decl! { let ghost from = table; }
    let next = Table {
        order: from_its_end(&table.order),
        ..table
    };
    proof_decl! { let ghost mid = next; }
    let order = next.running(profile);
    let limit = limited(n, stated);
    proof_decl! { let ghost (by, most) = (order.formal(), limit.formal()); }
    let to = Table {
        plan: next.plan.keep(limit, Keys::None, order),
        ..next
    };
    proof! {
        let start = seq![("input"@, from.plan.formal()), ("n"@, most), ("per"@, formal::Json::List(Seq::empty()))];
        assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
        assert(crate::made::each(Seq::<Term>::empty()) == formal::Json::List(Seq::empty())) by {
            assert(crate::made::each(Seq::<Term>::empty())->List_0 =~= Seq::empty());
        }
        let fields = start + seq![("order"@, by)];
        reveal_strlit("node");
        reveal_strlit("input");
        reveal_strlit("n");
        reveal_strlit("per");
        reveal_strlit("order");
        assert("node"@.len() == 4 && "input"@.len() == 5 && "n"@.len() == 1 && "per"@.len() == 3 && "order"@[0] == 'o' && "order"@.len() == 5 && "input"@[0] == 'i');
        assert forall|me: Lowering| #[trigger] carries(me, from, me, to) by {
            lemma_goes_on_itself(me);
            super::stopped::lemma_carries_first(me, from, me, to, fields);
        }
        assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, to, *of, first)]
            of.does == Does::Head(*cut) implies stage_said(me, from, me, to, *of, first) by {
            lemma_tailed(me, from, mid, to, *of, first, *cut, n as nat, most, by);
        }
    }
    Ok(to)
}

verus! {

#[verifier::spinoff_prover]
proof fn lemma_tailed(
    me: Lowering,
    from: Table,
    mid: Table,
    to: Table,
    of: Stage,
    first: bool,
    cut: Cut,
    n: nat,
    most: formal::Json,
    by: formal::Json,
)
    requires
        of.does == Does::Head(cut),
        of.name@ == "tail"@,
        cut_said(of, cut, seq!["limit"@]),
        how_many(of, cut) == Some(n),
        counts(most, n),
        mid == (Table { order: mid.order, ..from }),
        turns(from.order) ==> (mid.order matches Running::By(next) && is_turned(
            keys_of(from.order),
            next@,
        )),
        mid.order matches Running::By(keys) ==> runs_by(by, keys@),
        to == (Table { plan: to.plan, ..mid }),
        is_node(
            to.plan.formal(),
            "keep"@,
            seq![
                ("input"@, from.plan.formal()),
                ("n"@, most),
                ("per"@, formal::Json::List(Seq::empty())),
            ] + seq![("order"@, by)],
        ),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if turns(from.order) {
        let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
        let (keys, next) = (the_keys(from.order), the_keys(mid.order));
        let none = Seq::<formal::Json>::empty();
        assert(keeps(to.plan.formal(), from.plan.formal(), n, none, MissingKey::Drop, next@)) by {
            let start = seq![
                ("input"@, from.plan.formal()),
                ("n"@, most),
                ("per"@, formal::Json::List(none)),
            ];
            assert(start + Seq::<(Text, formal::Json)>::empty() =~= start);
            assert(counts(most, n) && runs_by(by, next@));
        }
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) implies flows(me, to, given(whole, of, first, may)) by {
            let more = given(whole, of, first, may);
            reveal(flows);
            let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
                order_known(all, from.order, values) && table_of(
                    from.plan.formal(),
                    all,
                    as_told(whole, cols, from.order, values, may),
                );
            let less = from_end(cols, may);
            lemma_table_turned(all, whole, cols, from.plan.formal(), keys, next, values, may);
            lemma_turned_known(all, keys@, next@, values);
            assert forall|g: Ground, f: Flow| #[trigger] less(g, f) && f.cols == cols implies more(
                g,
                Flow { rows: upto(f.rows, n), cols },
            ) by {
                let b = choose|b: Flow| #[trigger]
                    may(g, b) && b.cols == cols && f == (Flow { rows: b.rows.reverse(), cols });
                let after = Flow { rows: upto(f.rows, n), cols };
                reveal_strlit("head");
                reveal_strlit("tail");
                super::headed::lemma_same_rows(cols, after.rows);
                assert(command(asks_of(g, whole), of, first, b, after));
            }
            lemma_first_told(
                all,
                whole,
                cols,
                from.plan.formal(),
                to.plan.formal(),
                n,
                MissingKey::Drop,
                mid.order,
                all_turned(values),
                less,
                more,
            );
            assert(order_known(all, to.order, all_turned(values)));
        }
    }
}

// ---- reverse, and the commands that change only what is shown
/// Whether something is said of a command that no form is read of.
#[verifier::opaque]
pub(in crate::spl) open spec fn tells_unread(of: Stage) -> bool {
    of.name@ == "reverse"@ && of.options@.len() == 0 || shown_only(of.name@)
}

} // verus!

/// `reverse`, and a command that changes only what is shown.
#[verus_spec(r =>
    ensures
        match r {
            Ok(made) => (forall|me: Lowering| #[trigger] carries(me, table, me, made.table)) && forall|me: Lowering, first: bool| #![trigger stage_said(me, table, me, made.table, *of, first)]
                of.does is Unread ==> stage_said(me, table, me, made.table, *of, first),
            Err(from) => from == table && !tells_unread(*of),
        },
)]
pub(super) fn unread(of: &Stage, table: Table) -> Result<Made, Table> {
    proof! { reveal(tells_unread); }
    let name = of.name.as_str();
    proof_decl! { let ghost from = table; }
    if name == "reverse" && of.options.is_empty() {
        let to = Table {
            order: from_its_end(&table.order),
            ..table
        };
        proof! {
            assert forall|me: Lowering| #[trigger] carries(me, from, me, to) by {
                super::stopped::lemma_carries_placed(me, from, to);
            }
            assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, to, *of, first)]
                of.does is Unread implies stage_said(me, from, me, to, *of, first) by {
                lemma_reversed(me, from, to, *of, first);
            }
        }
        return Ok(Made {
            table: to,
            left_out: Some("an order is written in the stage that reads it"),
        });
    }
    let shown = name == "fieldformat"
        || name == "highlight"
        || name == "hilite"
        || name == "iconify"
        || name == "localop"
        || name == "noop"
        || name == "redistribute"
        || name == "require"
        || name == "rtorder";
    if !shown {
        return Err(table);
    }
    proof! {
        assert forall|me: Lowering| #[trigger] carries(me, from, me, from) by {
                super::stopped::lemma_carries_placed(me, from, from);
            }
            assert forall|me: Lowering, first: bool| #![trigger stage_said(me, from, me, from, *of, first)]
            of.does is Unread implies stage_said(me, from, me, from, *of, first) by {
            lemma_shown(me, from, *of, first);
        }
    }
    Ok(Made {
        table,
        left_out: Some("it changes how the results are shown or run, and no alert"),
    })
}

verus! {

/// A command that changes only what is shown leaves the table.
proof fn lemma_shown(me: Lowering, from: Table, of: Stage, first: bool)
    requires
        of.does is Unread,
        shown_only(of.name@),
    ensures
        stage_said(me, from, me, from, of, first),
{
    lemma_goes_on_itself(me);
    reveal_strlit("reverse");
    reveal_strlit("fieldformat");
    reveal_strlit("highlight");
    reveal_strlit("hilite");
    reveal_strlit("iconify");
    reveal_strlit("localop");
    reveal_strlit("noop");
    reveal_strlit("redistribute");
    reveal_strlit("require");
    reveal_strlit("rtorder");
    assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger] flows(me, from, may) implies flows(
        me,
        from,
        given(me.whole(), of, first, may),
    ) by {
        let more = given(me.whole(), of, first, may);
        assert forall|g: Ground, f: Flow| #[trigger] may(g, f) implies more(g, f) by {
            assert(command(asks_of(g, me.whole()), of, first, f, f));
        }
        lemma_wider_flow(me, from, may, more);
    }
}

/// `reverse` gives the table from its end.
#[verifier::spinoff_prover]
proof fn lemma_reversed(me: Lowering, from: Table, to: Table, of: Stage, first: bool)
    requires
        of.does is Unread,
        of.name@ == "reverse"@,
        of.options@.len() == 0,
        to == (Table { order: to.order, ..from }),
        turns(from.order) ==> (to.order matches Running::By(next) && is_turned(
            keys_of(from.order),
            next@,
        )),
    ensures
        stage_said(me, from, me, to, of, first),
{
    lemma_goes_on_itself(me);
    if turns(from.order) {
        let (whole, cols, all) = (me.whole(), cols_of(from), names(me));
        let (keys, next) = (the_keys(from.order), the_keys(to.order));
        assert forall|may: spec_fn(Ground, Flow) -> bool| #[trigger]
            flows(me, from, may) implies flows(me, to, given(whole, of, first, may)) by {
            let more = given(whole, of, first, may);
            let less = from_end(cols, may);
            assert(flows(me, to, less)) by {
                reveal(flows);
                let values = choose|values: spec_fn(Ground, Record) -> Seq<Value>| #[trigger]
                    order_known(all, from.order, values) && table_of(
                        from.plan.formal(),
                        all,
                        as_told(whole, cols, from.order, values, may),
                    );
                lemma_table_turned(all, whole, cols, from.plan.formal(), keys, next, values, may);
                lemma_turned_known(all, keys@, next@, values);
                assert(order_known(all, to.order, all_turned(values)));
            }
            assert forall|g: Ground, f: Flow| #[trigger] less(g, f) implies more(g, f) by {
                let b = choose|b: Flow| #[trigger]
                    may(g, b) && b.cols == cols && f == (Flow { rows: b.rows.reverse(), cols });
                super::headed::lemma_same_rows(cols, f.rows);
                assert(command(asks_of(g, whole), of, first, b, f));
            }
            lemma_wider_flow(me, to, less, more);
        }
    }
}

} // verus!
