//! What `coalesce` tells of a value and what stands in for it.
//!
//! Only ghost code: a normal build has none of it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::many::lemma_call_gives;
#[cfg(verus_keep_ghost)]
use super::*;
#[cfg(verus_keep_ghost)]
use crate::made::{each as each_term, terms_say};

/// Names, letter by letter.
#[cfg(verus_keep_ghost)]
macro_rules! spelled {
    ($($name:literal)*) => { verus_proof_expr! {{ $( reveal_strlit($name); )* }} };
}

verus! {

/// `coalesce` without an option is read as itself.
pub proof fn lemma_is_coalesce(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("coalesce"@, args), f),
    ensures
        f == (means::Function::Coalesce { empty: means::Choice::Set(false) }),
{
    spelled!["lower" "upper" "length" "substring" "concat" "trim" "replace" "capture" "split" "join" "truncate" "cast" "add" "subtract" "multiply" "divide" "modulo" "abs" "floor" "ceil" "sqrt" "log" "pow" "round" "least" "greatest" "coalesce" "args" "empty"];
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::coalesce_form);
    reveal_with_fuel(member, 3);
    let j = call_json("coalesce"@, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(canonical_get(j, "call"@) == Some(formal::Json::Str("coalesce"@)));
    assert(canonical_get(j, "empty"@) is None);
}

/// "The first value that is not `missing`" of two, as a draft has it.
pub proof fn lemma_first_there(
    w: World,
    r: Term,
    value: Term,
    other: Term,
    at: Scope,
    v: Value,
    u: Value,
)
    requires
        r.formal() == call_json("coalesce"@, each_term(seq![value, other])),
        forall|x: means::Term| #[trigger]
            says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each_term(seq![value, other]),
                xs,
            ) && says_function(call_json("coalesce"@, each_term(seq![value, other])), f)),
        worth(w, value, at, v),
        worth(w, other, at, u),
    ensures
        worth(
            w,
            r,
            at,
            if v is Missing {
                u
            } else {
                v
            },
        ),
{
    let args = seq![value, other];
    let is = if v is Missing {
        u
    } else {
        v
    };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        is,
    ) by {
        if let means::Term::Call(f, xs, _) = x {
            lemma_is_coalesce(each_term(args), f);
            let all = each_term(args)->List_0;
            assert(all[0] == value.formal() && all[1] == other.formal());
            assert(says_term(all[0], xs[0]) && says_term(all[1], xs[1]));
            let values = seq![v, u];
            assert forall|i: int| 0 <= i < xs.len() implies gives(
                w,
                #[trigger] xs[i],
                at,
                values[i],
            ) by {}
            lemma_first_of_two(w.env, values, v, u);
            lemma_call_gives(w, f, xs, false, at, values, is);
        }
    }
}

/// What `coalesce` gives for two values.
proof fn lemma_first_of_two(e: Env, args: Seq<Value>, v: Value, u: Value)
    requires
        args == seq![v, u],
    ensures
        forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger]
            call(
                e,
                means::Function::Coalesce { empty: means::Choice::Set(false) },
                args,
                false,
                inner,
            ) == Ok::<Value, Stop>(
                if v is Missing {
                    u
                } else {
                    v
                },
            ),
{
    reveal(call);
    reveal_with_fuel(Seq::filter, 3);
    let left = |v: Value|
        !(v is Missing) && !(taken(e, means::Choice::Set(false)) && one(v) == Value::Str(
            Seq::empty(),
        ));
    assert(args.drop_last() =~= seq![v]);
    assert(args.drop_last().drop_last() =~= Seq::empty());
    assert(!taken(e, means::Choice::Set(false)));
}

} // verus!
