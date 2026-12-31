//! A number as the double nearest to it, which `CASE` and `COALESCE` make of the later
//! values that stand beside a `double` ("the rest of the numeric field or value" is cast
//! to the first, `ImplicitCasting` of `Analyzer.java`).

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, Stop};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, one};
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::meaning;
#[cfg(verus_keep_ghost)]
use crate::called::lemma_one_again;
#[cfg(verus_keep_ghost)]
use crate::cast::casting;
use crate::form::Term;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, call_json, each, lemma_absent, lemma_there, plainly, put_in, says_function,
    says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::many::{is_call, lemma_call_gives, lemma_is_call};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, worth};
#[cfg(verus_keep_ghost)]
use crate::words::Fraction;
use crate::words::Kind;

verus! {

/// A value that is a number or none, and no list.
pub(super) open spec fn scalar_number(v: Value) -> bool {
    v is Missing || v is Int || v is Real
}

/// Whether a term is that of `base` as a double, for each value of `base` that is
/// a number or none.
pub(super) open spec fn widened_of(base: Term, t: Term) -> bool {
    forall|w: World, at: Scope, v: Value| #[trigger]
        worth(w, base, at, v) && scalar_number(v) ==> worth(w, t, at, meaning::as_double(v))
}

/// `cast` to `real` of such a value is the double nearest to it.
proof fn lemma_as_real(v: Value)
    requires
        scalar_number(v),
    ensures
        number::cast(v, Kind::Real, None, Fraction::Cut) == meaning::as_double(v),
{
}

/// A call of `cast` to `real` over each element of a list gives that for a value
/// that is no list.
proof fn lemma_each_cast(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        scalar_number(v),
    ensures
        call(e, casting(Kind::Real, None, Fraction::Cut), seq![v], true, inner) == Ok::<
            Value,
            Stop,
        >(meaning::as_double(v)),
{
    reveal(call);
    reveal(function);
    lemma_one_again(v);
    lemma_as_real(v);
    let own = seq![v].map_values(|v: Value| one(v));
    assert(own =~= seq![one(v)]);
    assert(own[0] == one(v));
    assert(opentide_semantics::function::some_missing(own) <==> one(v) is Missing);
    assert(opentide_semantics::function::some_list(own, 0) <==> one(v) is List);
}

/// What `cast` with `to` and the lists written is, one option after the other.
proof fn lemma_widened_made(parts: Seq<formal::Json>, given: Seq<Term>)
    requires
        parts.len() == 3,
        parts[0] == call_json("cast"@, each(given)),
        put_in(parts[0], "to"@, Kind::Real.formal(), parts[1]),
        put_in(parts[1], "lists"@, formal::Json::Str("each"@), parts[2]),
    ensures
        is_call(parts[2], "cast"@, given, true),
        get(parts[2], "call"@) == Some(formal::Json::Str("cast"@)),
        get(parts[2], "to"@) == Some(Kind::Real.formal()),
        get(parts[2], "on_fail"@) is None,
        get(parts[2], "unit"@) is None,
        get(parts[2], "fraction"@) is None,
        plainly(parts[2]),
        get(parts[2], "const"@) is None,
        get(parts[2], "field"@) is None,
        get(parts[2], "bool"@) is None,
{
    reveal_strlit("call");
    reveal_strlit("args");
    reveal_strlit("to");
    reveal_strlit("lists");
    reveal_strlit("on_fail");
    reveal_strlit("unit");
    reveal_strlit("fraction");
    reveal_strlit("field");
    reveal_strlit("const");
    reveal_strlit("bool");
    reveal_strlit("row");
    let all = parts[0]->Object_0;
    lemma_absent(all);
    lemma_there(all, 0);
    lemma_there(all, 1);
}

/// Such a call is read as `cast` to `real` with its defaults.
proof fn lemma_widened_read(j: formal::Json, f: means::Function)
    requires
        says_function(j, f),
        get(j, "call"@) == Some(formal::Json::Str("cast"@)),
        get(j, "to"@) == Some(Kind::Real.formal()),
        get(j, "on_fail"@) is None,
        get(j, "unit"@) is None,
        get(j, "fraction"@) is None,
    ensures
        f == casting(Kind::Real, None, Fraction::Cut),
{
    reveal_strlit("lower");
    reveal_strlit("upper");
    reveal_strlit("length");
    reveal_strlit("substring");
    reveal_strlit("concat");
    reveal_strlit("trim");
    reveal_strlit("replace");
    reveal_strlit("capture");
    reveal_strlit("split");
    reveal_strlit("join");
    reveal_strlit("truncate");
    reveal_strlit("cast");
    Kind::Real.lemma_reads();
    Fraction::Cut.lemma_reads();
    reveal(says_function);
    reveal(form::function_form);
    reveal(form::cast_form);
    assert(form::word_of::<Kind>(Kind::Real.formal()) == Some(Kind::Real));
}

} // verus!

/// A number as the double nearest to it, and each of a list so; null stays null.
#[verus_spec(r =>
    ensures
        widened_of(of, r),
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        get(r.formal(), "bool"@) is None,
)]
pub(super) fn widened(of: Term) -> Term {
    let args = vec![of];
    proof_decl! { let ghost given = args@; }
    let bare = Term::call("cast", args);
    proof_decl! { let ghost first = bare.formal(); }
    let typed = bare.with("to", Kind::Real);
    proof_decl! { let ghost second = typed.formal(); }
    let r = typed.with("lists", "each");
    proof! {
        lemma_widened_made(seq![first, second, r.formal()], given);
        assert(given =~= seq![of]);
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of, at, v) && scalar_number(v) implies worth(w, r, at, meaning::as_double(v)) by {
            assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, meaning::as_double(v)) by {
                lemma_is_call(r.formal(), "cast"@, given, true, x);
                let f = x->Call_0;
                let xs = x->Call_1;
                reveal_strlit("call");
                lemma_widened_read(r.formal(), f);
                assert(xs.len() == 1);
                assert(each(given)->List_0[0] == of.formal());
                assert(says_term(of.formal(), xs[0]));
                assert(gives(w, xs[0], at, v));
                assert forall|inner: spec_fn(int, Value) -> Fate<Value>| #[trigger] call(w.env, f, seq![v], true, inner) == Ok::<Value, Stop>(meaning::as_double(v)) by {
                    lemma_each_cast(w.env, v, inner);
                }
                lemma_call_gives(w, f, xs, true, at, seq![v], meaning::as_double(v));
            }
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::widened;
    use crate::form::Term;
    use opentide_mir::Kind as Is;

    /// The options of a call, each with its text.
    fn options(of: &Term) -> Vec<(&str, &str)> {
        let Is::Object(all) = &of.draft().kind else {
            return Vec::new();
        };
        all.iter()
            .filter_map(|(key, value)| match &value.kind {
                Is::Str(text) => Some((key.as_str(), text.as_str())),
                _ => None,
            })
            .collect()
    }

    #[test]
    fn a_number_is_cast_to_a_real_over_each_element_of_a_list() {
        let made = widened(Term::field("n", None));
        assert_eq!(
            options(&made),
            [("call", "cast"), ("to", "real"), ("lists", "each")]
        );
    }
}
