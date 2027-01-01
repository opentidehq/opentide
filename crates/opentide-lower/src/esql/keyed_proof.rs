//! What the columns that a `SORT` writes its keys in hold, value by value: what
//! `Lower::sort_key` and `end` (`esql/sorted.rs`) give of the value of a
//! key, and that two of them compare as `stages::order_of` says of the two values.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Fate, Scope, Stop};
use opentide_semantics::function::{call, extreme, sorted};
use opentide_semantics::meaning::World;
use opentide_semantics::module as means;
use opentide_semantics::stood::lemma_keys;
use opentide_semantics::value::{Text, Value, key, keys, listed};
use vstd::prelude::*;

use super::compared_proof::plain_address;
use super::lists_proof::{
    by_keys, lemma_end_call, lemma_not_after_on, lemma_pick, lemma_sort_call, not_after,
    nothing_if_empty,
};
use super::ordered_proof::{in_text, lemma_networks};
use super::value::Ty;
use crate::called::{comes_out, lemma_call_worth, made_call};
use crate::form::{Predicate, Term, Value as _};
use crate::made::{cases_say, says, says_term};
use crate::told::algebra::lemma_choose_gives;
use crate::told::exact::{comes_to, lemma_settled, only, settled};
use crate::told::filled::stays_truth;
use crate::told::rows::{lemma_key_turn, lemma_placed_slot, slot};
use crate::told::{answer, gives, second, tells, there, worth};

verus! {

// The least or the greatest of a value ------------------------------------------------
/// The value of a list that a module orders it by: the first of it in order, or the last.
pub(super) open spec fn own_key(v: Value, greatest: bool) -> Value {
    if !there(v) {
        Value::Missing
    } else if greatest {
        sorted(listed(v), by_keys()).last()
    } else {
        sorted(listed(v), by_keys())[0]
    }
}

/// The extreme of some is one of them, and none is beyond it.
proof fn lemma_extreme_bound(items: Seq<Value>, greatest: bool)
    requires
        items.len() > 0,
    ensures
        items.contains(extreme(items, greatest)),
        forall|i: int|
            0 <= i < items.len() ==> if greatest {
                not_after(#[trigger] items[i], extreme(items, greatest))
            } else {
                not_after(extreme(items, greatest), items[i])
            },
    decreases items.len(),
{
    let x = items.last();
    lemma_keys(key(x), key(x));
    if items.len() == 1 {
        assert(items[0] == x);
    } else {
        let rest = items.drop_last();
        let best = extreme(rest, greatest);
        let end = extreme(items, greatest);
        lemma_extreme_bound(rest, greatest);
        lemma_key_turn(key(x), key(best));
        lemma_keys(key(best), key(best));
        let m = choose|m: int| 0 <= m < rest.len() && rest[m] == best;
        assert(items[m] == best);
        assert(items[items.len() - 1] == x);
        assert forall|i: int| 0 <= i < items.len() implies if greatest {
            not_after(#[trigger] items[i], end)
        } else {
            not_after(end, items[i])
        } by {
            if i < rest.len() {
                assert(rest[i] == items[i]);
                if greatest {
                    lemma_not_after_on(items[i], best, end);
                } else {
                    lemma_not_after_on(end, best, items[i]);
                }
            }
        }
    }
}

/// Neither of two is after the other where a comparison does not tell them apart.
proof fn lemma_same_place(a: Value, b: Value)
    requires
        not_after(a, b),
        not_after(b, a),
    ensures
        key(a) == key(b),
{
    lemma_key_turn(key(a), key(b));
    lemma_keys(key(a), key(b));
}

/// What a module orders a list by has the place of the extreme that the query orders it by.
pub(super) proof fn lemma_own_key(v: Value, greatest: bool)
    requires
        there(v),
    ensures
        key(own_key(v, greatest)) == key(extreme(listed(v), greatest)),
        listed(v).contains(own_key(v, greatest)),
        listed(v).len() > 0,
{
    let items = listed(v);
    let all = sorted(items, by_keys());
    assert(items.len() > 0) by {
        if let Value::List(of) = v {
            assert(of.len() == 0 ==> of =~= Seq::empty());
        }
    }
    lemma_pick(items, greatest);
    lemma_extreme_bound(items, greatest);
    let best = extreme(items, greatest);
    let m = choose|m: int| 0 <= m < items.len() && items[m] == best;
    if greatest {
        let end = all.last();
        assert(all[all.len() - 1] == end);
        let n = choose|n: int| 0 <= n < items.len() && items[n] == end;
        assert(not_after(items[n], best));
        lemma_all_there(items, m);
        let k = choose|k: int| 0 <= k < all.len() && all[k] == best;
        assert(not_after(all[k], end));
        lemma_same_place(end, best);
    } else {
        assert(all[0] == extreme(items, false));
    }
}

/// Each of some is among them sorted.
proof fn lemma_all_there(items: Seq<Value>, m: int)
    requires
        0 <= m < items.len(),
    ensures
        sorted(items, by_keys()).contains(items[m]),
    decreases items.len(),
{
    let by = by_keys();
    let x = items.last();
    let before = items.drop_last();
    let prev = sorted(before, by);
    let all = sorted(items, by);
    lemma_placed_slot(prev, x, by);
    let k = slot(prev, x, by);
    assert(all == prev.insert(k, x));
    if m == before.len() {
        assert(all[k] == x);
    } else {
        lemma_all_there(before, m);
        assert(before[m] == items[m]);
        let n = choose|n: int| 0 <= n < prev.len() && prev[n] == items[m];
        assert(all[if n < k {
            n
        } else {
            n + 1
        }] == items[m]);
    }
}

/// `get` of nothing is nothing.
#[verifier::spinoff_prover]
proof fn lemma_get_none(e: Env, end: int, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Get, seq![Value::Missing, Value::Int(end)], false, inner) == Ok::<
            Value,
            Stop,
        >(Value::Missing),
{
    reveal(call);
    let args = seq![Value::Missing, Value::Int(end)];
    assert(args[0] == Value::Missing);
    assert(opentide_semantics::function::some_missing(args));
}

/// `get(sorted, 0)` and `get(sorted, -1)` of a value's list are what a module orders it by.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_end_worth(
    w: World,
    at: Scope,
    of: Term,
    all: Term,
    some: Term,
    place: Term,
    r: Term,
    v: Value,
    greatest: bool,
)
    requires
        worth(w, of, at, v),
        made_call(all, means::Function::ListSort, seq![of]),
        made_call(r, means::Function::Get, seq![some, place]),
        super::lists_proof::kept_if_some(all, some),
        super::fits::fits_64(listed(v).len() as int),
        worth(
            w,
            place,
            at,
            Value::Int(
                if greatest {
                    -1
                } else {
                    0
                },
            ),
        ),
    ensures
        worth(w, r, at, own_key(v, greatest)),
{
    hide(sorted);
    let end: int = if greatest {
        -1
    } else {
        0
    };
    let items = sorted(listed(v), by_keys());
    let had = if v is Missing {
        Value::Missing
    } else {
        Value::List(items)
    };
    assert(comes_out(w.env, means::Function::ListSort, seq![v], had)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::ListSort, seq![v], false, inner) == Ok::<Value, Stop>(
                had,
            ) by {
            lemma_sort_call(w.env, v, inner);
            assert((|a: Value, b: Value| keys(key(a), key(b))) =~= by_keys());
        }
    }
    lemma_call_worth(w, all, means::Function::ListSort, seq![of], at, seq![v], had);
    if listed(v).len() > 0 {
        lemma_pick(listed(v), greatest);
    } else {
        assert(items.len() == 0) by {
            reveal(sorted);
        }
        assert(v == Value::List(Seq::empty())) by {
            assert(listed(v) =~= Seq::empty());
        }
    }
    let kept = if v is Missing {
        Value::Missing
    } else {
        nothing_if_empty(items)
    };
    assert(worth(w, some, at, kept));
    let got = own_key(v, greatest);
    let args = seq![kept, Value::Int(end)];
    assert(comes_out(w.env, means::Function::Get, args, got)) by {
        assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(w.env, means::Function::Get, args, false, inner) == Ok::<Value, Stop>(got) by {
            if there(v) {
                lemma_end_call(w.env, items, end, inner);
            } else {
                lemma_get_none(w.env, end, inner);
            }
        }
    }
    assert(seq![some, place][0] == some && seq![some, place][1] == place);
    lemma_call_worth(w, r, means::Function::Get, seq![some, place], at, args, got);
}

// One key ------------------------------------------------------------------------------
/// The question that the engine is asked of a key whose order only it knows.
pub(super) open spec fn asked_way(v: Value, greatest: bool) -> Seq<Value> {
    seq![
        v,
        Value::Str(
            if greatest {
                "DESC"@
            } else {
                "ASC"@
            },
        ),
    ]
}

/// What the engine answers to it.
pub(super) open spec fn engine_key(e: Env, v: Value, greatest: bool) -> Value {
    answer(e, "order of the field's type"@, asked_way(v, greatest))
}

/// Whether the lowering leaves the order of a type to the engine.
pub(super) open spec fn engine_orders(e: Env, ty: Ty, id: Text) -> bool {
    ty is Ip || ty is Version || (ty is Unknown && second(e, id))
}

/// What the column of a key holds.
pub(super) open spec fn key_of(
    e: Env,
    ty: Ty,
    id: Text,
    one: bool,
    v: Value,
    greatest: bool,
) -> Value {
    if ty is Ip && one {
        v
    } else if engine_orders(e, ty, id) {
        engine_key(e, v, greatest)
    } else {
        own_key(v, greatest)
    }
}

/// What the column before it holds, which tells the addresses that come before every IPv4
/// one.
pub(super) open spec fn low_of(v: Value) -> Value {
    if v matches Value::Ip(true, n) && n < 0x1_0000_0000_0000 {
        Value::Int(0)
    } else if there(v) {
        Value::Int(1)
    } else {
        Value::Missing
    }
}

/// One is above none, as numbers of a comparison.
pub(super) proof fn lemma_unit()
    ensures
        opentide_semantics::value::two_to(1074) > 0,
{
    super::texts_proof::lemma_two_to(1074);
}

/// A text that the lowering writes is worth itself.
pub(super) proof fn lemma_text_there(w: World, of: Term, at: Scope, s: Text)
    requires
        forall|x: means::Term| #[trigger]
            says_term(of.formal(), x) ==> x == means::Term::Const(Value::Str(s)),
    ensures
        worth(w, of, at, Value::Str(s)),
{
    assert forall|x: means::Term| #[trigger] says_term(of.formal(), x) implies gives(
        w,
        x,
        at,
        Value::Str(s),
    ) by {
        crate::told::lemma_plain_gives(w, x, at, Value::Str(s));
    }
}

/// What a value has to be for these to be what the lowering's terms give.
pub(super) open spec fn key_ready(ty: Ty, v: Value) -> bool {
    &&& super::fits::fits_64(listed(v).len() as int)
    &&& ty is Ip ==> (v is List || v is Missing || v is Ip) && plain_address(v)
}

/// A truth that is the only one is told.
proof fn lemma_only_tells(
    w: World,
    p: means::Predicate,
    at: Scope,
    truth: opentide_semantics::truth::Truth,
)
    requires
        comes_to(w, p, at, only(truth)),
    ensures
        tells(w, p, at, truth is True),
{
    assert(comes_to(w, p, at, settled(truth is True))) by {
        reveal(comes_to);
    }
    lemma_settled(w, p, at, truth is True);
}

/// The column that tells the addresses below every IPv4 one.
#[verifier::spinoff_prover]
pub(super) proof fn lemma_low_worth(
    w: World,
    at: Scope,
    low: Predicate,
    present: Predicate,
    of: Term,
    zero: Term,
    first: Term,
    r: Term,
    v: Value,
)
    requires
        !(v is List),
        v is Missing || v is Ip,
        plain_address(v),
        worth(w, of, at, v),
        stays_truth(w, low, at, in_text(w, v, "::/80"@)),
        forall|p: means::Predicate| #[trigger]
            says(present.formal(), p) ==> (p matches means::Predicate::Present(x, empty)
                && says_term(of.formal(), x) && empty == means::Choice::Set(false)),
        worth(w, zero, at, Value::Int(0)),
        worth(w, first, at, Value::Int(1)),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Choose(ps, other) && cases_say(
                seq![(low, zero), (present, first)],
                ps,
            ) && other is None),
    ensures
        worth(w, r, at, low_of(v)),
{
    lemma_networks(w, v);
    let is_low = in_text(w, v, "::/80"@) is True;
    let cases = seq![(low, zero), (present, first)];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        low_of(v),
    ) by {
        let ps = x->Choose_0;
        assert(cases[0] == (low, zero) && cases[1] == (present, first));
        assert(says(low.formal(), ps[0].0) && says_term(zero.formal(), ps[0].1));
        assert(says(present.formal(), ps[1].0) && says_term(first.formal(), ps[1].1));
        assert(crate::told::filled::elsewhere(at, at));
        lemma_only_tells(w, ps[0].0, at, in_text(w, v, "::/80"@));
        let term = ps[1].0->Present_0;
        assert(says_term(of.formal(), term));
        assert(gives(w, term, at, v));
        crate::told::lemma_present_tells(w, term, at, v);
        let holds = seq![is_low, there(v)];
        let k: int = if is_low {
            0
        } else if there(v) {
            1
        } else {
            2
        };
        assert(gives(w, ps[0].1, at, Value::Int(0)));
        assert(gives(w, ps[1].1, at, Value::Int(1)));
        lemma_choose_gives(w, ps, None, at, k, holds, low_of(v));
    }
}

} // verus!
