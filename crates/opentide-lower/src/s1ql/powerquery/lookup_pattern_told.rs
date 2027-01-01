//! What the pattern of a `=:wildcard` key is worth.
//!
//! Only ghost code: a normal build has none of it.
use opentide_s1ql::hunt::How;
use opentide_semantics::address::{ip_text, place, read_network, short_number};
use opentide_semantics::canonical::{get, member};
use opentide_semantics::env::{Env, Fate, Scope, Stop, taken};
use opentide_semantics::form;
use opentide_semantics::function::{all_texts, call, function, in_base, type_name};
use opentide_semantics::json as formal;
use opentide_semantics::meaning::{World, pred};
use opentide_semantics::module as means;
use opentide_semantics::spelled::{lemma_pred, nth_term};
use opentide_semantics::test::{compare, compared_with, folded, lemma_compared_alone, stands_for};
use opentide_semantics::text::{
    decimal, digits_value, find, fold, glob, joined, leading, pieces, split,
};
use opentide_semantics::value::{Text, Value, key, listed, one};
use opentide_semantics::words::{Case, Wildcards};
use opentide_semantics::written::lemma_decimal;
use vstd::prelude::*;

use super::super::calls::{casting, comes, lemma_cast_made, lemma_core};
use super::super::meaning::case_of;
use super::flows::{Hunting, carries, hunted};
use super::lookup_read_told::*;
use super::lookup_told::*;
use super::meaning::combine::{
    has_pattern, key_matches, like, prefix_length, printed, read_as_texts,
};
use super::meaning::{Hunted, second};
use super::meaning::{cell, on};
use crate::called::{lemma_arguments_give, lemma_call_gives};
use crate::form::{Op, Predicate, Term, Unknown, Value as _};
use crate::made::{
    Reads as _, call_json, case_says, cases_say, compares, dressed, lemma_absent, lemma_dressed,
    lemma_dressed_term, lemma_test, lemma_usual, op_says, open_json, opens, put_in, says,
    says_function, says_term, terms_say,
};
use crate::told::algebra::lemma_choose_gives;
use crate::told::fields::{lemma_open_option, lemma_param_gives};
use crate::told::plans::{Ground, Names, ground};
use crate::told::{
    alike, gives, lemma_each, lemma_open_tells, lemma_test_holds, meets, plain, tells, true_when,
    usual, worth,
};
use crate::words::{As, Elements};

/// The names of functions and members, letter by letter.
macro_rules! letters {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

// ---- The pattern of a key
/// What `split` at `\` and `join` by two of them make of a value: its text with each doubled.
pub open spec fn doubled_value(v: Value) -> Value {
    match opentide_semantics::json::as_text(v) {
        Some(t) => Value::Str(doubled(t)),
        None => Value::Missing,
    }
}

/// What `split` at `\` gives of a value.
pub open spec fn cut_value(v: Value) -> Value {
    match opentide_semantics::json::as_text(v) {
        Some(t) => Value::List(split(t, "\\"@).map_values(|s: Text| Value::Str(s))),
        None => Value::Missing,
    }
}

/// `split` at `\`.
pub(super) proof fn lemma_cut_comes(e: Env, v: Value)
    requires
        v == one(v),
    ensures
        comes(e, means::Function::Split, seq![v, Value::Str("\\"@)], cut_value(v)),
{
    let by = Value::Str("\\"@);
    let args = seq![v, by];
    let ones = args.map_values(|v: Value| one(v));
    opentide_semantics::value::lemma_one_is_settled(v);
    assert(one(by) == by);
    assert(ones =~= args);
    reveal(call);
    reveal(function);
    if v is Missing {
        assert(opentide_semantics::function::some_missing(args)) by {
            assert(args[0] is Missing);
        }
    } else {
        assert(!opentide_semantics::function::some_missing(args));
        if v is List {
            assert(opentide_semantics::function::some_list(args, 0)) by {
                assert(args[0] is List);
            }
        } else {
            assert(!opentide_semantics::function::some_list(args, 0));
        }
    }
}

/// The texts of some texts are they.
pub proof fn lemma_all_texts(parts: Seq<Text>)
    ensures
        all_texts(parts.map_values(|s: Text| Value::Str(s))) == Some(parts),
    decreases parts.len(),
{
    let values = parts.map_values(|s: Text| Value::Str(s));
    if parts.len() > 0 {
        lemma_all_texts(parts.drop_last());
        assert(values.drop_last() =~= parts.drop_last().map_values(|s: Text| Value::Str(s)));
        assert(one(values.last()) == values.last());
        assert(parts.drop_last().push(parts.last()) =~= parts);
    } else {
        assert(parts =~= Seq::empty());
    }
}

/// `join` by two `\`s of what [`lemma_cut_comes`] gives.
pub(super) proof fn lemma_join_comes(e: Env, v: Value)
    ensures
        comes(
            e,
            means::Function::Join,
            seq![cut_value(v), Value::Str("\\\\"@)],
            doubled_value(v),
        ),
{
    reveal_strlit("\\");
    reveal_strlit("\\\\");
    assert("\\"@ =~= seq!['\\']);
    assert("\\\\"@ =~= seq!['\\', '\\']);
    let by = Value::Str("\\\\"@);
    let cut = cut_value(v);
    let args = seq![cut, by];
    reveal(call);
    reveal(function);
    assert(one(by) == by);
    match opentide_semantics::json::as_text(v) {
        Some(t) => {
            let parts = split(t, "\\"@);
            lemma_split_doubled(t);
            lemma_all_texts(parts);
            assert(!opentide_semantics::function::some_missing(args));
            assert(listed(cut) == parts.map_values(|s: Text| Value::Str(s)));
        },
        None => {
            assert(opentide_semantics::function::some_missing(args)) by {
                assert(args[0] is Missing);
            }
        },
    }
}

/// `coalesce` of two values.
pub(super) proof fn lemma_either_comes(e: Env, a: Value, b: Value)
    ensures
        comes(
            e,
            means::Function::Coalesce { empty: means::Choice::Set(false) },
            seq![a, b],
            if a is Missing {
                b
            } else {
                a
            },
        ),
{
    let args = seq![a, b];
    reveal(call);
    let keeps = |v: Value|
        !(v is Missing) && !(taken(e, means::Choice::Set(false)) && v == Value::Str(Seq::empty()));
    reveal_with_fuel(Seq::filter, 3);
    assert(args.drop_last() =~= seq![a]);
    assert(seq![a].drop_last() =~= Seq::<Value>::empty());
    assert(args.filter(keeps) =~= if a is Missing {
        if b is Missing {
            Seq::empty()
        } else {
            seq![b]
        }
    } else if b is Missing {
        seq![a]
    } else {
        seq![a, b]
    });
}

/// What `type_of` gives of a value that is read, which is nothing of a missing one.
pub open spec fn kind_value(v: Value) -> Value {
    if v is Missing {
        Value::Missing
    } else {
        Value::Str(type_name(v))
    }
}

/// `type_of`.
pub(super) proof fn lemma_type_comes(e: Env, v: Value)
    ensures
        comes(e, means::Function::TypeOf, seq![v], kind_value(v)),
{
    let args = seq![v];
    reveal(call);
    reveal(function);
    if v is Missing {
        assert(opentide_semantics::function::some_missing(args)) by {
            assert(args[0] is Missing);
        }
    } else {
        assert(!opentide_semantics::function::some_missing(args));
    }
}

/// A value's type is `string` where it is a text.
pub proof fn lemma_string_kind(v: Value)
    ensures
        (kind_value(v) == Value::Str("string"@)) == (v is Str),
{
    reveal_strlit("string");
    reveal_strlit("bool");
    reveal_strlit("int");
    reveal_strlit("real");
    reveal_strlit("time");
    reveal_strlit("duration");
    reveal_strlit("ip");
    reveal_strlit("list");
    reveal_strlit("map");
    if !(v is Missing) && !(v is Str) {
        assert(type_name(v).len() != 6 || type_name(v)[0] != 's');
        assert("string"@.len() == 6 && "string"@[0] == 's');
    }
}

/// `=` of a text that is the type of a value is true where that is `string`.
pub proof fn lemma_type_test(
    w: World,
    r: Predicate,
    made: formal::Json,
    of: Term,
    value: Term,
    at: Scope,
    v: Value,
)
    requires
        compares(
            made,
            of.formal(),
            Op::Eq(None),
            formal::Json::List(seq![value.formal()]),
            crate::words::Truth::False.formal(),
        ),
        dressed(r.formal(), made),
        worth(w, of, at, kind_value(v)),
        worth(w, value, at, Value::Str("string"@)),
    ensures
        true_when(w, r, at, v is Str),
{
    let x = kind_value(v);
    let y = Value::Str("string"@);
    let list = formal::Json::List(seq![value.formal()]);
    let missing = crate::words::Truth::False.formal();
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        v is Str,
    ) by {
        lemma_dressed(r.formal(), made, p);
        lemma_usual(made, of.formal(), Op::Eq(None), list, missing, p);
        let test = p->Test_0;
        crate::words::Truth::False.lemma_reads();
        assert(says_term(value.formal(), test.values[0])) by {
            assert(list->List_0[0] == value.formal());
        }
        assert(gives(w, test.test, at, x));
        assert(gives(w, test.values[0], at, y));
        assert(usual(test));
        lemma_exact_reads(w);
        assert(op_says(Op::Eq(None), test.op) && case_says(Op::Eq(None), test.case));
        lemma_test_holds(w, test, x, seq![y]);
        opentide_semantics::value::lemma_one_is_settled(y);
        assert(one(x) == x && one(y) == y);
        lemma_compared_alone(y);
        assert(stands_for(y) =~= seq![y]);
        lemma_string_kind(v);
        let equal = probe(means::Op::Eq, Case::Exact, false);
        lemma_equals(w.env, w.module.tokenizers, Case::Exact, x, y);
        lemma_compare_alike(w.env, w.module.tokenizers, test, equal, x, y);
        assert(folded(Case::Exact, x) == x && folded(Case::Exact, y) == y) by {
            if let Value::Str(t) = x {
                assert(fold(Case::Exact, t) == t);
            }
            assert(fold(Case::Exact, "string"@) == "string"@);
        }
        if x is Str {
            assert((key(x) == key(y)) == (x == y));
        }
        assert((compare(w.env, w.module.tokenizers, equal, x, y) is True) == (v is Str));
        let holds = opentide_semantics::test::test(w.env, w.module.tokenizers, test, x, seq![y])
            is True;
        assert(holds == (v is Str)) by {
            let (all, against) = (listed(x), compared_with(seq![y], Elements::Any));
            if v is Str {
                assert(listed(x) =~= seq![x]);
                assert(meets(w, test, all[0], against[0]));
            }
            if holds {
                let (i, j) = choose|i: int, j: int|
                    0 <= i < all.len() && 0 <= j < against.len() && #[trigger] meets(
                        w,
                        test,
                        all[i],
                        against[j],
                    );
                assert(all[i] == x);
            }
        }
        lemma_one_value_tells(w, test, at, x, y, v is Str);
    }
}

} // verus!
