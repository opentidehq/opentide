//! What is claimed of the terms that [`mixed`](super::mixed) makes `sort`'s keys of.
//!
//! Only ghost code: a normal build has none of it.
#[cfg(verus_keep_ghost)]
use super::meaning::stages::rows::found;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_has_text;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::Reads as _;
#[cfg(verus_keep_ghost)]
use crate::told::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use crate::words::{Case, Dialect};
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, numbered_group, some_list, some_missing};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module::CaptureGroup;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::Asks;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, one};
#[cfg(verus_keep_ghost)]
use opentide_semantics::words::NoMatch;
use vstd::prelude::*;

verus! {

/// What a group of a pattern's first match holds in a text: nothing of what is no text.
pub(in crate::spl) open spec fn part_value(p: Text, group: nat, v: Value) -> Value {
    match v {
        Value::Str(t) => match found(p, Asks::First, t) {
            Some(ms) => if ms.len() > 0 {
                match numbered_group(ms[0], group) {
                    Some(s) => Value::Str(s),
                    None => Value::Missing,
                }
            } else {
                Value::Missing
            },
            None => Value::Missing,
        },
        _ => Value::Missing,
    }
}

/// `capture` of a group by its number, as the module says it.
pub(in crate::spl) open spec fn part_call(p: Text, group: nat) -> means::Function {
    means::Function::Capture {
        pattern: p,
        dialect: means::Choice::Set(Dialect::Pcre),
        case: means::Choice::Set(Case::Exact),
        flags: Seq::empty(),
        group: Some(CaptureGroup::Number(group)),
        no_match: means::Choice::Set(NoMatch::Missing),
        all: means::Choice::Set(false),
        max: None,
    }
}

/// It is read as that.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_part_read(j: formal::Json, p: Text, group: u32)
    requires
        get(j, "call"@) == Some(formal::Json::Str("capture"@)),
        get(j, "pattern"@) == Some(formal::Json::Str(p)),
        get(j, "dialect"@) == Some(Dialect::Pcre.formal()),
        get(j, "case"@) == Some(Case::Exact.formal()),
        get(j, "group"@) == Some(formal::Json::Int(group as int)),
        get(j, "all"@) is None,
        get(j, "flags"@) is None,
        get(j, "no_match"@) is None,
        get(j, "max"@) is None,
    ensures
        super::expression::texted::reads_as(j, part_call(p, group as nat)),
{
    letters!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture"];
    Dialect::Pcre.lemma_reads();
    Case::Exact.lemma_reads();
    reveal(form::function_form);
    reveal(form::capture_form);
}

/// What the call gives of one value that is a text or nothing.
#[verifier::spinoff_prover]
proof fn lemma_part_called(
    e: Env,
    p: Text,
    group: nat,
    v: Value,
    inner: spec_fn(int, Value) -> Fate<Value>,
)
    requires
        v is Str || v is Missing,
    ensures
        call(e, part_call(p, group), seq![v], false, inner) == Ok::<Value, Stop>(
            part_value(p, group, v),
        ),
{
    reveal(call);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(one(v) == v);
    assert(own =~= seq![v]);
    assert(own[0] == v);
    if v is Missing {
        assert(some_missing(own));
    } else {
        assert(!some_missing(own));
        assert(!some_list(own, 0));
        lemma_has_text(v);
        reveal(function);
    }
}

/// So a term that reads as that call is worth it.
#[verifier::spinoff_prover]
pub(in crate::spl) proof fn lemma_part_gives(
    w: opentide_semantics::meaning::World,
    at: Scope,
    x: means::Term,
    p: Text,
    group: nat,
    v: Value,
)
    requires
        v is Str || v is Missing,
        x matches means::Term::Call(g, xs, to) && g == part_call(p, group) && !to && xs.len() == 1
            && crate::told::gives(w, xs[0], at, v),
    ensures
        crate::told::gives(w, x, at, part_value(p, group, v)),
{
    let u = part_value(p, group, v);
    let f = part_call(p, group);
    assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
        call(w.env, f, seq![v], false, inner) == Ok::<Value, Stop>(u) by {
        lemma_part_called(w.env, p, group, v, inner);
    }
    lemma_call_gives(w, f, x->Call_1, false, at, seq![v], u);
}

} // verus!
