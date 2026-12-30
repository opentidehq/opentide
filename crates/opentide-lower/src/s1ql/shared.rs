//! A value that an expression reads several times.
//!
//! What is proved: it is worth the same however it is written.
use opentide_core::ByteSpan;
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::{get as keyed, member};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Fate, Scope, each as each_fate};
#[cfg(verus_keep_ghost)]
use opentide_semantics::form;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::{call, function, get, present};
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::{World, term as value_of_term};
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::spelled::inner_of;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Value;
use vstd::prelude::*;

use super::place::Lower;
use crate::called::mapped;
#[cfg(verus_keep_ghost)]
use crate::called::{lemma_arguments_give, lemma_call_gives};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Constant, Json, Term};
#[cfg(verus_keep_ghost)]
use crate::made::{call_json, each, says_function, says_term, terms_say};
use crate::placed::term;
use crate::session::Session;
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, gives, lemma_constant_worth, lemma_each, lemma_get_named, lemma_plain_gives, worth,
};

/// The most parts a value has that is written several times. A larger one is written
/// once, with a name.
const MOST_COPIED: usize = 24;

/// A value that is read several times.
#[verus_verify]
pub struct Shared {
    /// What reads it.
    pub read: Term,
    /// The value itself, where `read` reads it by its name.
    pub once: Option<Term>,
    /// That name: one that no query can write.
    pub name: &'static str,
}

/// Whether a value is small enough to be written several times.
// unproved(no-decision): either way the value is the same
#[verus_verify(external_body)]
fn is_small(of: &Term) -> bool {
    let mut count = 0;
    let mut open: Vec<&Json> = vec![of.draft()];
    while let Some(next) = open.pop() {
        count += 1;
        if count > MOST_COPIED {
            return false;
        }
        match &next.kind {
            Is::List(items) => open.extend(items),
            Is::Object(members) => open.extend(members.iter().map(|(_, v)| v)),
            _ => {}
        }
    }
    true
}

verus! {

impl Shared {
    /// The value it has where nothing is named yet.
    pub open spec fn whole(self) -> Term {
        match self.once {
            Some(of) => of,
            None => self.read,
        }
    }
}

/// Where a part is read that a shared value is around: it has its name there.
pub open spec fn inner(of: Shared, here: Scope, v: Value) -> Scope {
    match of.once {
        // The value alone in a list, so that a missing one is there too.
        Some(_) => Scope {
            elements: here.elements.insert(
                of.name@,
                Value::List(
                    if v is Missing {
                        Seq::empty()
                    } else {
                        seq![v]
                    },
                ),
            ),
            ..here
        },
        None => here,
    }
}

/// A list of one value: a missing one is left out.
pub proof fn lemma_one_listed(v: Value)
    ensures
        present(seq![v]) == if v is Missing {
            Seq::<Value>::empty()
        } else {
            seq![v]
        },
{
    reveal_with_fuel(Seq::filter, 2);
    assert(seq![v].drop_last() =~= Seq::empty());
    assert(present(seq![v]) =~= if v is Missing {
        Seq::<Value>::empty()
    } else {
        seq![v]
    });
}

/// The function `list` is read as itself.
proof fn lemma_list_named(args: formal::Json, f: means::Function)
    requires
        says_function(call_json("list"@, args), f),
    ensures
        f is List,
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
    reveal_strlit("add");
    reveal_strlit("subtract");
    reveal_strlit("multiply");
    reveal_strlit("divide");
    reveal_strlit("modulo");
    reveal_strlit("abs");
    reveal_strlit("floor");
    reveal_strlit("ceil");
    reveal_strlit("sqrt");
    reveal_strlit("log");
    reveal_strlit("pow");
    reveal_strlit("round");
    reveal_strlit("least");
    reveal_strlit("greatest");
    reveal_strlit("coalesce");
    reveal_strlit("bin");
    reveal_strlit("date_diff");
    reveal_strlit("date_part");
    reveal_strlit("format_time");
    reveal_strlit("parse_time");
    reveal_strlit("format_number");
    reveal_strlit("parse_json");
    reveal_strlit("to_json");
    reveal_strlit("get");
    reveal_strlit("list");
    reveal_strlit("call");
    reveal_strlit("args");
    reveal(says_function);
    reveal(form::function_form);
    reveal_with_fuel(member, 3);
    let j = call_json("list"@, args);
    let of = j->Object_0;
    assert(of.drop_last().drop_last() =~= Seq::empty());
    assert(keyed(j, "call"@) == Some(formal::Json::Str("list"@)));
}

/// What a call without options is read as, where it has these arguments.
spec fn read_as(r: Term, name: Seq<char>, args: Seq<Term>) -> bool {
    forall|x: means::Term| #[trigger]
        says_term(r.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
            each(args),
            xs,
        ) && says_function(call_json(name, each(args)), f))
}

/// The list of one value has it, or nothing.
proof fn lemma_listed_worth(w: World, r: Term, of: Term, at: Scope, v: Value)
    requires
        read_as(r, "list"@, seq![of]),
        worth(w, of, at, v),
    ensures
        worth(w, r, at, Value::List(present(seq![v]))),
{
    let made = Value::List(present(seq![v]));
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        made,
    ) by {
        let f = x->Call_0;
        let xs = x->Call_1;
        lemma_list_named(each(seq![of]), f);
        lemma_arguments_give(w, seq![of], xs, at, seq![v]);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![v],
            false,
            inner_of(w, f, here),
        ) == Fate::<Value>::Ok(made) by {
            reveal(call);
        }
        lemma_call_gives(w, f, xs, at, seq![v], made);
    }
}

/// What `get` is as a function of its two values.
#[verifier::spinoff_prover]
proof fn lemma_get_is(e: Env, args: Seq<Value>, inner: spec_fn(int, Value) -> Fate<Value>)
    requires
        args.len() == 2,
    ensures
        function(e, means::Function::Get, args, inner) == Fate::<Value>::Ok(get(args[0], args[1])),
{
    hide(get);
    reveal(function);
}

/// A call of `get` gives what is under the key.
#[verifier::spinoff_prover]
proof fn lemma_get(e: Env, of: Seq<Value>, n: int, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(e, means::Function::Get, seq![Value::List(of), Value::Int(n)], false, inner) == Fate::<
            Value,
        >::Ok(get(Value::List(of), Value::Int(n))),
{
    hide(get);
    let args = seq![Value::List(of), Value::Int(n)];
    assert(args.len() == 2 && args[0] == Value::List(of) && args[1] == Value::Int(n));
    lemma_get_is(e, args, inner);
    reveal(call);
}

/// What `get` gives for the first of such a list.
proof fn lemma_first(e: Env, v: Value, inner: spec_fn(int, Value) -> Fate<Value>)
    ensures
        call(
            e,
            means::Function::Get,
            seq![Value::List(present(seq![v])), Value::Int(0)],
            false,
            inner,
        ) == Fate::<Value>::Ok(v),
{
    lemma_one_listed(v);
    lemma_get(e, present(seq![v]), 0, inner);
}

/// So the first of the list of one value is that value.
proof fn lemma_first_worth(w: World, r: Term, of: Term, zero: Term, at: Scope, v: Value)
    requires
        read_as(r, "get"@, seq![of, zero]),
        worth(w, of, at, Value::List(present(seq![v]))),
        worth(w, zero, at, Value::Int(0)),
    ensures
        worth(w, r, at, v),
{
    let values = seq![Value::List(present(seq![v])), Value::Int(0)];
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        v,
    ) by {
        let f = x->Call_0;
        let xs = x->Call_1;
        lemma_get_named(each(seq![of, zero]), f);
        lemma_arguments_give(w, seq![of, zero], xs, at, values);
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            values,
            false,
            inner_of(w, f, here),
        ) == Fate::<Value>::Ok(v) by {
            lemma_first(w.env, v, inner_of(w, f, here));
        }
        lemma_call_gives(w, f, xs, at, values, v);
    }
}

/// `list_map` over a list of one list makes one value of it, with the element
/// under its name.
proof fn lemma_one_mapped(
    w: World,
    r: Term,
    of: Term,
    name: Seq<char>,
    make: Term,
    at: Scope,
    element: Value,
    u: Value,
)
    requires
        crate::called::is_mapped(r, of, name, make),
        worth(w, of, at, Value::List(seq![element])),
        worth(w, make, Scope { elements: at.elements.insert(name, element), ..at }, u),
    ensures
        worth(w, r, at, Value::List(present(seq![u]))),
{
    let made = Value::List(present(seq![u]));
    let listed_one = Value::List(seq![element]);
    let bound = Scope { elements: at.elements.insert(name, element), ..at };
    assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(
        w,
        x,
        at,
        made,
    ) by {
        let f = x->Call_0;
        let xs = x->Call_1;
        let m = *f->ListMap_make;
        lemma_arguments_give(w, seq![of], xs, at, seq![listed_one]);
        assert(gives(w, m, bound, u));
        assert forall|here: Scope| #[trigger] alike(here, at) implies call(
            w.env,
            f,
            seq![listed_one],
            false,
            inner_of(w, f, here),
        ) == Fate::<Value>::Ok(made) by {
            let inner = inner_of(w, f, here);
            let there = here.element(0, name, element);
            assert(alike(there, bound));
            assert(value_of_term(w, m, there) matches Ok(got) && got == u) by {
                reveal(gives);
            }
            let g = |i: int| inner(i, seq![element][i]);
            lemma_each(1, g);
            assert(g(0) == value_of_term(w, m, there));
            assert forall|i: int| 0 <= i < 1 implies (#[trigger] g(i)) is Ok by {}
            let found = each_fate(1, g)->Ok_0;
            assert(g(0) == Fate::<Value>::Ok(found[0]));
            assert(found =~= seq![u]);
            assert(seq![listed_one][0] == listed_one);
            reveal(call);
            reveal(function);
        }
        lemma_call_gives(w, f, xs, at, seq![listed_one], made);
    }
}

} // verus!

/// A list of one value.
#[verus_spec(r => ensures read_as(r, "list"@, seq![of]))]
fn listed_one(s: &Session<'_>, of: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost given = of; }
    let of = vec![of];
    proof! { assert(of@ =~= seq![given]); }
    let made = Term::call("list", of);
    proof_decl! { let ghost written = made; }
    let r = term(s, made, at);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(written.formal(), x) by {}
    }
    r
}

/// The first of a list.
#[verus_spec(r => ensures read_as(r, "get"@, seq![of, zero]))]
fn first_of(s: &Session<'_>, of: Term, zero: Term, at: ByteSpan) -> Term {
    proof_decl! { let ghost (given, first) = (of, zero); }
    let of = vec![of, zero];
    proof! { assert(of@ =~= seq![given, first]); }
    let made = Term::call("get", of);
    proof_decl! { let ghost written = made; }
    let r = term(s, made, at);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies says_term(written.formal(), x) by {}
    }
    r
}

#[verus_verify]
impl Lower<'_, '_> {
    /// A value to read several times.
    #[verus_spec(r =>
        ensures
            r.name@ == name@,
            forall|w: World, here: Scope, v: Value| #[trigger] worth(w, of, here, v) ==> worth(w, r.whole(), here, v) && worth(w, r.read, inner(r, here, v), v),
    )]
    pub fn share(&self, of: Term, name: &'static str, at: ByteSpan) -> Shared {
        if is_small(&of) {
            return Shared {
                read: of,
                once: None,
                name,
            };
        }
        let element = Term::element(name);
        proof_decl! { let ghost written = element; }
        let element = term(self.s, element, at);
        let zero = Constant::Int(0);
        proof_decl! { let ghost number = zero; }
        let zero = Term::constant(zero);
        proof_decl! { let ghost constant = zero; }
        let zero = term(self.s, zero, at);
        proof_decl! { let ghost (named, first, given) = (element, zero, of); }
        let read = first_of(self.s, element, zero, at);
        let r = Shared {
            read,
            once: Some(of),
            name,
        };
        proof! {
            assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, given, here, v) implies worth(w, r.whole(), here, v) && worth(w, r.read, inner(r, here, v), v) by {
                let there = inner(r, here, v);
                let kept = Value::List(present(seq![v]));
                lemma_one_listed(v);
                assert(there.elements == here.elements.insert(name@, kept));
                assert forall|x: means::Term| #[trigger] says_term(named.formal(), x) implies gives(w, x, there, kept) by {
                    assert(says_term(written.formal(), x));
                    lemma_plain_gives(w, x, there, kept);
                }
                assert forall|x: means::Term| #[trigger] says_term(first.formal(), x) implies (x matches means::Term::Const(c)
                    && crate::made::constant_says(number.says(), c)) by {
                    assert(says_term(constant.formal(), x));
                }
                lemma_constant_worth(w, number, first, there);
                lemma_first_worth(w, r.read, named, first, there, v);
            }
        }
        r
    }

    /// What is made of a shared value, with the value around it: a list of one list,
    /// which has the value or nothing, whose one element is what is made of it.
    #[verus_spec(r =>
        ensures
            forall|w: World, here: Scope, v: Value, u: Value|
                #![trigger worth(w, of.whole(), here, v), worth(w, made, inner(of, here, v), u)]
                worth(w, of.whole(), here, v) && worth(w, made, inner(of, here, v), u) ==> worth(w, r, here, u),
    )]
    pub fn unshare(&self, of: Shared, made: Term, at: ByteSpan) -> Term {
        proof_decl! { let ghost (shared, said) = (of, made); }
        let Some(value) = of.once else { return made };
        proof_decl! { let ghost given = value; }
        let kept = listed_one(self.s, value, at);
        proof_decl! { let ghost one_list = kept; }
        let outer = listed_one(self.s, kept, at);
        proof_decl! { let ghost two_lists = outer; }
        let over = mapped(outer, of.name, made);
        proof_decl! { let ghost written = over; }
        let over = term(self.s, over, at);
        let zero = Constant::Int(0);
        proof_decl! { let ghost number = zero; }
        let zero = Term::constant(zero);
        proof_decl! { let ghost (each_of, first) = (over, zero); }
        let r = first_of(self.s, over, zero, at);
        proof! {
            assert(crate::called::is_mapped(each_of, two_lists, shared.name@, said)) by {
                assert forall|x: means::Term| #[trigger] says_term(each_of.formal(), x) implies says_term(written.formal(), x) by {}
            }
            assert forall|w: World, here: Scope, v: Value, u: Value|
                #![trigger worth(w, shared.whole(), here, v), worth(w, said, inner(shared, here, v), u)]
                worth(w, shared.whole(), here, v) && worth(w, said, inner(shared, here, v), u) implies worth(w, r, here, u) by {
                let element = Value::List(present(seq![v]));
                lemma_one_listed(v);
                lemma_one_listed(element);
                lemma_listed_worth(w, one_list, given, here, v);
                lemma_listed_worth(w, two_lists, one_list, here, element);
                assert(inner(shared, here, v) == (Scope { elements: here.elements.insert(shared.name@, element), ..here }));
                lemma_one_mapped(w, each_of, two_lists, shared.name@, said, here, element, u);
                lemma_constant_worth(w, number, first, here);
                lemma_first_worth(w, r, each_of, first, here, u);
            }
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::form::Constant;

    #[test]
    fn a_value_of_many_parts_is_not_small() {
        let one = || Term::constant(Constant::Int(1));
        assert!(is_small(&one()));
        assert!(is_small(&Term::call("add", vec![one(), one()])));
        let many = (0..MOST_COPIED).map(|_| one()).collect();
        assert!(!is_small(&Term::call("concat", many)));
    }

    /// A value of exactly `MOST_COPIED` parts is small, one of two more is not.
    #[test]
    fn a_value_of_the_most_parts_is_small_and_one_more_is_not() {
        let one = || Term::constant(Constant::Int(1));
        // A call is 3 parts (the call, its name and its list of arguments), an argument that is
        // a constant 2 (an object and its value), and one that is a call of its own 3 more.
        let call = |constants: usize| {
            let mut arguments: Vec<Term> = (0..constants).map(|_| one()).collect();
            arguments.push(Term::call("list", Vec::new()));
            Term::call("concat", arguments)
        };
        assert!(is_small(&call(0)));
        assert!(is_small(&call((MOST_COPIED - 6) / 2)));
        assert!(!is_small(&call((MOST_COPIED - 6) / 2 + 1)));
    }
}
