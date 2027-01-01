//! Where the plan of a `lookup` and its meaning differ, as witnesses (#5731). `lookup` and
//! `key_test` of `combine.rs` are not proved until these are settled.
//!
//! Only ghost code: a normal build has none of it.
use opentide_semantics::env::{Env, Site, picked};
use opentide_semantics::function::get;
use opentide_semantics::module as means;
use opentide_semantics::value::{Text, Value, key, one};
use opentide_semantics::words::Case;
use vstd::prelude::*;

use crate::told::{lemma_test_holds, meets, plain};
use opentide_semantics::meaning::World;

verus! {

/// A key's test takes any element of a value of several: it is true of the row of the table that
/// holds one of them, whose key is not that of the whole value.
proof fn one_element_of_several_meets(w: World, a: Text, b: Text)
    requires
        a != b,
    ensures
        ({
            let several = Value::List(seq![Value::Str(a), Value::Str(b)]);
            let p = plain(means::Op::Eq, Case::Exact);
            &&& opentide_semantics::test::test(
                w.env,
                w.module.tokenizers,
                p,
                Value::Str(a),
                seq![several],
            ) is True
            &&& key(one(several)) != key(one(Value::Str(a)))
        }),
{
    let several = Value::List(seq![Value::Str(a), Value::Str(b)]);
    let p = plain(means::Op::Eq, Case::Exact);
    lemma_test_holds(w, p, Value::Str(a), seq![several]);
    let against = opentide_semantics::test::compared_with(seq![several], opentide_semantics::words::Elements::Any);
    opentide_semantics::test::lemma_compared_alone(several);
    assert(against[0] == Value::Str(a));
    assert(meets(w, p, Value::Str(a), against[0])) by {
        reveal(opentide_semantics::test::compare);
    }
    assert(one(Value::Str(a)) == Value::Str(a));
    assert(opentide_semantics::value::listed(Value::Str(a))[0] == Value::Str(a));
    assert(key(several) != key(Value::Str(a))) by {
        reveal_with_fuel(key, 2);
    }
}

/// The bits of an address that is written without a prefix are missing, which the order of
/// `longest_prefix` puts last, although the meaning's prefix of it is the longest there is.
proof fn no_prefix_has_no_bits(address: Text)
    ensures
        get(Value::List(seq![Value::Str(address)]), Value::Int(1)) is Missing,
{
}

/// A `keep` in no order takes the first of the rows in the order that the engine picks, which may
/// be the second row of the table.
proof fn engine_may_pick_the_second(e: Env, site: Site)
    requires
        (e.order)(site, 2) == seq![1int, 0int],
    ensures
        picked(e, site, 2)[0] == 1,
{
}

} // verus!
