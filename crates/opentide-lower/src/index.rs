//! What the index of Elasticsearch answers, for the languages that ask it: a
//! field's values beside a literal, which it reads as one of the field's own.
//!
//! What is proved: a box, a test and a choice of several are read as what their
//! names say; and a value is equal to, before or after a literal, or in a network,
//! exactly when `indexed` says so.

#[cfg(verus_keep_ghost)]
use opentide_semantics::canonical::get;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::{Env, Scope};
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::function::type_name;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::test::compare;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Text, Value, listed, one};
use vstd::prelude::*;

use crate::eql::value::{Literal, Reading};
use crate::esql::value::Ty;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::indexed::{
    self, Stands, all_stand, anything, asked, compared, has_every_ipv4_in, in_one_of, in_some,
    index_asked, is_beside, is_literal, is_one, is_ranged, itself, mapped_to, of_type, op_of,
    own_address, sign_of, some_value, stands, texts, typed, within,
};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, argument_says, box_says, call_json, each, each_says, lemma_usual, opens, plainly,
    says, says_function, says_term, terms_say,
};
#[cfg(verus_keep_ghost)]
use crate::pattern::views;
use crate::texts::address::{as_mapped, as_own, every_ipv4, is_odd_address};
#[cfg(verus_keep_ghost)]
use crate::told::{
    alike, answer, asks, asks_of_event, gives, lemma_all_tells, lemma_asks_worth,
    lemma_constant_worth, lemma_known, lemma_literal_tells, lemma_one_of_tells, lemma_open_tells,
    lemma_plain_gives, lemma_settle_tells, lemma_some_tells, lemma_tests_tell, lemma_text_worth,
    lemma_truth_tells, lemma_type_gives, one_meets, one_of, plain, says_so, second, tells, tests,
    true_when, type_said, value_in, worth,
};
#[cfg(verus_keep_ghost)]
use crate::words::Case;
use crate::words::{Depends, OnFailure, Repeats, Truth};

/// A value, and its type.
#[verus_verify]
pub struct Val {
    /// What it is.
    pub term: Term,
    /// Its type.
    pub ty: Ty,
}

#[verus_verify]
impl Val {
    /// A term of a type.
    #[verus_spec(r =>
        ensures
            r.term == term,
            r.ty == ty,
    )]
    pub const fn new(term: Term, ty: Ty) -> Self {
        Self { term, ty }
    }
}

/// The operator of a range.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Order {
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

#[verus_verify]
impl Order {
    /// Its test.
    #[verus_spec(r =>
        ensures
            meant(r) == Some(op_of(self)),
    )]
    pub const fn op(self) -> Op {
        match self {
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
        }
    }

    /// How a query writes it.
    #[verus_spec(r =>
        ensures
            r@ == sign_of(self),
    )]
    pub const fn sign(self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

verus! {

/// A box is no constant and no column.
proof fn lemma_box_is_no_value(of: Boxed)
    ensures
        get(formal::Json::Object(of.says()), "const"@) is None,
        get(formal::Json::Object(of.says()), "field"@) is None,
{
    reveal_strlit("const");
    reveal_strlit("field");
    reveal_strlit("box");
    reveal_strlit("args");
    reveal_strlit("why");
    reveal_strlit("reads");
    reveal_strlit("same_answer");
    reveal_strlit("on_failure");
    reveal_with_fuel(opentide_semantics::canonical::member, 7);
}

} // verus!
/// A box of a call that nothing but its arguments decides.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        get(r.formal(), "const"@) is None,
        get(r.formal(), "field"@) is None,
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> asks(x, name@, args@),
)]
pub fn pure(name: &str, args: Vec<Term>) -> Term {
    let mut all: Vec<Argument> = Vec::new();
    proof_decl! { let ghost given = args@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all@ == given.take(iter.index() as int).map_values(|one: Term| Argument::Of(one)),
    ))]
    for one in args {
        proof_decl! { let ghost n = iter.index() as int; }
        all.push(Argument::Of(one));
        proof! {
            assert(all@ =~= given.take(n + 1).map_values(|one: Term| Argument::Of(one)));
        }
    }
    proof! { assert(given.take(given.len() as int) =~= given); }
    let mut of = Boxed::new(name, Why::Unsupported, all);
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    proof_decl! { let ghost asked = of; }
    let r = Term::boxed(of);
    proof! {
        lemma_box_is_no_value(asked);
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies asks(x, name@, given) by {
            let call = x->Opaque_0;
            assert(box_says(asked, call));
            assert forall|i: int| 0 <= i < given.len() && plainly((#[trigger] given[i]).formal()) implies (
                call.args[i] matches means::Argument::Term(None, t) && says_term(given[i].formal(), t)) by {
                assert(asked.args@[i] == Argument::Of(given[i]));
                assert(argument_says(asked.args@[i], call.args[i]));
            }
        }
    }
    r
}

/// The same of a call of the event too, which is given each column by its name,
/// and then the terms.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|x: means::Term| #[trigger] says_term(r.formal(), x) ==> asks_of_event(x, name@, args@),
)]
pub fn pure_of_event(name: &str, args: Vec<Term>) -> Term {
    let mut all: Vec<Argument> = vec![Argument::Row];
    proof_decl! { let ghost given = args@; }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            all@ == seq![Argument::Row] + given.take(iter.index() as int).map_values(|one: Term| Argument::Of(one)),
    ))]
    for one in args {
        proof_decl! { let ghost n = iter.index() as int; }
        all.push(Argument::Of(one));
        proof! {
            assert(all@ =~= seq![Argument::Row] + given.take(n + 1).map_values(|one: Term| Argument::Of(one)));
        }
    }
    proof! { assert(given.take(given.len() as int) =~= given); }
    let mut of = Boxed::new(name, Why::Unsupported, all);
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    proof_decl! { let ghost asked = of; }
    let r = Term::boxed(of);
    proof! {
        assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies asks_of_event(x, name@, given) by {
            let call = x->Opaque_0;
            assert(box_says(asked, call));
            assert(asked.args@[0] == Argument::Row);
            assert(argument_says(asked.args@[0], call.args[0]));
            assert forall|i: int| 0 <= i < given.len() && plainly((#[trigger] given[i]).formal()) implies (
                call.args[i + 1] matches means::Argument::Term(None, t) && says_term(given[i].formal(), t)) by {
                assert(asked.args@[i + 1] == Argument::Of(given[i]));
                assert(argument_says(asked.args@[i + 1], call.args[i + 1]));
            }
        }
    }
    r
}

/// A test, which a missing value does not meet.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> tests(p, of, op, values@),
)]
pub fn test(of: Term, op: Op, values: Vec<Term>) -> Predicate {
    let r = Predicate::test(of, op, values, Truth::False);
    proof! {
        assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tests(p, of, op, values@) by {
            lemma_usual(r.formal(), of.formal(), op, each(values@), Truth::False.formal(), p);
            Truth::False.lemma_reads();
            let all = each(values@)->List_0;
            let ps = p->Test_0.values;
            assert forall|i: int| 0 <= i < values@.len() implies says_term((#[trigger] values@[i]).formal(), ps[i]) by {
                assert(all[i] == values@[i].formal());
            }
        }
    }
    r
}

/// One of some, which none is where there are none.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, of@),
)]
pub fn any_of(mut of: Vec<Predicate>) -> Predicate {
    proof_decl! { let ghost given = of@; }
    let Some(last) = of.pop() else {
        return Predicate::literal(Truth::False);
    };
    if of.is_empty() {
        return last;
    }
    of.push(last);
    proof! { assert(of@ =~= given); }
    Predicate::some_of(of)
}

/// Not it, for a language whose conditions are true or false.
#[verus_spec(r =>
    ensures
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> (p matches means::Predicate::Not(s)
            && *s matches means::Predicate::Settle(q) && says(of.formal(), *q)),
)]
pub fn negated(of: Predicate) -> Predicate {
    Predicate::not(Predicate::settle(of))
}

/// Whether a value stands so beside another.
#[verus_spec(r =>
    requires
        meant(op) is Some,
    ensures
        forall|w: World, at: Scope, v: Value, x: Value|
            #![trigger worth(w, *of, at, v), worth(w, value, at, x)]
            worth(w, *of, at, v) && worth(w, value, at, x) && !(x is List) ==> true_when(w, r, at, compared(w.env, w.module.tokenizers, meant(op)->0, v, x)),
)]
pub(crate) fn beside(of: &Term, op: Op, value: Term) -> Predicate {
    let own = of.again();
    proof_decl! { let ghost given = seq![value]; }
    let r = test(own, op, vec![value]);
    proof! {
        assert forall|w: World, at: Scope, v: Value, x: Value|
            #![trigger worth(w, *of, at, v), worth(w, value, at, x)]
            worth(w, *of, at, v) && worth(w, value, at, x) && !(x is List) implies true_when(w, r, at, compared(w.env, w.module.tokenizers, meant(op)->0, v, x)) by {
            assert(worth(w, own, at, v));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, compared(w.env, w.module.tokenizers, meant(op)->0, v, x)) by {
                lemma_tests_tell(w, p, own, op, given, at, v, seq![x]);
            }
        }
    }
    r
}

/// The time of a constant.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Time(at as int)),
)]
fn time(at: i64) -> Term {
    let of = Constant::Time(at);
    let r = Term::constant(of);
    proof! {
        assert forall|w: World, here: Scope| #[trigger] worth(w, r, here, Value::Time(at as int)) by {
            assert(value_in(of) == Some(Value::Time(at as int)));
            lemma_constant_worth(w, of, r, here);
        }
    }
    r
}

/// Whether a value stands so beside a time.
#[verus_spec(r =>
    requires
        meant(op) is Some,
    ensures
        forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) ==> true_when(w, r, here, compared(w.env, w.module.tokenizers, meant(op)->0, v, Value::Time(at as int))),
)]
fn beside_time(of: &Term, op: Op, at: i64) -> Predicate {
    let when = time(at);
    let r = beside(of, op, when);
    proof! {
        assert forall|w: World, here: Scope, v: Value| #[trigger] worth(w, *of, here, v) implies true_when(w, r, here, compared(w.env, w.module.tokenizers, meant(op)->0, v, Value::Time(at as int))) by {
            assert(worth(w, when, here, Value::Time(at as int)));
        }
    }
    r
}

/// The value of a field that a test of each looks at.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
        forall|w: World, here: Scope, i: nat, x: Value| #[trigger] worth(w, r, here.element(i, "t"@, x), x),
)]
pub(crate) fn element() -> Term {
    let r = Term::element("t");
    proof! {
        assert forall|w: World, here: Scope, i: nat, x: Value| #[trigger] worth(w, r, here.element(i, "t"@, x), x) by {
            assert forall|y: means::Term| #[trigger] says_term(r.formal(), y) implies gives(w, y, here.element(i, "t"@, x), x) by {
                lemma_plain_gives(w, y, here.element(i, "t"@, x), x);
            }
        }
    }
    r
}

/// Whether some value of a field is so.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value, is: spec_fn(Value) -> bool|
            worth(w, *of, at, v) && #[trigger] each_is(w, each, at, v, is) ==> true_when(w, r, at, some_value(v, is)),
)]
pub(crate) fn some_is(of: &Term, each: Predicate) -> Predicate {
    let own = of.again();
    let some = Predicate::some(own, "t", each);
    let r = Predicate::settle(some);
    proof! {
        assert forall|w: World, at: Scope, v: Value, is: spec_fn(Value) -> bool|
            worth(w, *of, at, v) && #[trigger] each_is(w, each, at, v, is) implies true_when(w, r, at, some_value(v, is)) by {
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, some_value(v, is)) by {
                let s = *p->Settle_0;
                assert(says(some.formal(), s));
                let (x, q) = (s->Some_0, *s->Some_2);
                assert(says_term(of.formal(), x));
                lemma_some_tells(w, x, "t"@, q, at, v, is);
                lemma_settle_tells(w, s, at, some_value(v, is));
            }
        }
    }
    r
}

/// A test of those values of a field that have a type.
#[verus_spec(r =>
    requires
        word@ != "missing"@,
    ensures
        forall|w: World, at: Scope, v: Value, is: spec_fn(Value) -> bool|
            worth(w, of.term, at, v) && #[trigger] each_is(w, then, at, v, is) ==> true_when(w, r, at, of_type(v, word@, is)),
)]
pub fn only_of(of: &Val, word: &str, then: Predicate) -> Predicate {
    let t = element();
    let args = vec![t];
    proof! { assert(args@ =~= seq![t]); }
    let kind = Term::call("type_of", args);
    let name = Term::text(word);
    let is = beside(&kind, Op::Eq(None), name);
    proof_decl! { let ghost both = seq![is, then]; }
    let each = Predicate::all(vec![is, then]);
    proof! {
        assert forall|w: World, at: Scope, v: Value, is_so: spec_fn(Value) -> bool|
            #[trigger] each_is(w, then, at, v, is_so) implies each_is(w, each, at, v, typed(word@, is_so)) by {
            assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, each,
                #[trigger] here.element(i as nat, "t"@, listed(v)[i]), typed(word@, is_so)(listed(v)[i])) by {
                let (s, x) = (here.element(i as nat, "t"@, listed(v)[i]), listed(v)[i]);
                assert(worth(w, t, s, x));
                lemma_kind(w, kind, t, s, x);
                lemma_is_kind(w.env, w.module.tokenizers, x, word@);
                lemma_text_worth(w, name, s, word@);
                lemma_both(w, each, is, then, s, type_name(x) == word@, is_so(x));
            }
        }
    }
    some_is(&of.term, each)
}

/// What the index answers of a value beside a literal.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, asked(w.env, operator@, itself(literal.means()))(v)),
)]
fn boxed(operator: &str, of: &Term, literal: &Literal) -> Predicate {
    let own = answered(operator, of, literal);
    let r = Predicate::settle(own);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, asked(w.env, operator@, itself(literal.means()))(v)) by {
            let holds = asked(w.env, operator@, itself(literal.means()))(v);
            assert(true_when(w, own, at, holds));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, holds) by {
                lemma_settle_tells(w, *p->Settle_0, at, holds);
            }
        }
    }
    r
}

/// The same, unknown where the index says nothing.
#[verus_spec(r =>
    requires
        plainly(of.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, asked(w.env, operator@, itself(literal.means()))(v)),
)]
fn answered(operator: &str, of: &Term, literal: &Literal) -> Predicate {
    let (own, value) = (of.again(), literal.term());
    proof_decl! { let ghost args = seq![own, value]; }
    let call = pure(operator, vec![own, value]);
    let r = Predicate::truth(call);
    proof! {
        let x = itself(literal.means());
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, asked(w.env, operator@, x)(v)) by {
            assert(worth(w, own, at, v));
            assert(worth(w, value, at, x));
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, says_so(w.env, operator@, seq![v, x])) by {
                let y = p->Truth_0;
                assert(says_term(call.formal(), y));
                lemma_asks_worth(w, y, operator@, args, at, seq![v, x]);
                lemma_truth_tells(w, y, at, answer(w.env, operator@, seq![v, x]));
            }
        }
    }
    r
}

/// A box of a comparison with a text that only the index reads: where the type of the
/// field is not known, for the values that are addresses beside a network, and for
/// those that are times beside any other.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) ==> true_when(w, r, at, index_asked(w.env, operator@, v, of.ty, itself(literal.means()))),
)]
pub fn boxed_by_index(operator: &str, of: &Val, literal: &Literal) -> Predicate {
    if matches!(of.ty, Ty::Unknown) {
        let network = match literal {
            Literal::Text(text) => is_odd_address(text),
            _ => false,
        };
        let word = if network { "ip" } else { "time" };
        proof! {
            reveal_strlit("ip");
            reveal_strlit("time");
            reveal_strlit("missing");
            assert(word@ == indexed::asked_of(itself(literal.means())));
        }
        boxed_of(operator, of, word, literal)
    } else {
        boxed(operator, &of.term, literal)
    }
}

/// The same for the values of a type.
#[verus_spec(r =>
    requires
        word@ != "missing"@,
    ensures
        forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) ==> true_when(w, r, at, of_type(v, word@, asked(w.env, operator@, itself(literal.means())))),
)]
fn boxed_of(operator: &str, of: &Val, word: &str, literal: &Literal) -> Predicate {
    let t = element();
    let each = answered(operator, &t, literal);
    let r = only_of(of, word, each);
    proof! {
        assert forall|w: World, at: Scope, v: Value|
            admits(w.module, w.env) && #[trigger] worth(w, of.term, at, v) implies true_when(w, r, at, of_type(v, word@, asked(w.env, operator@, itself(literal.means())))) by {
            let is = asked(w.env, operator@, itself(literal.means()));
            assert(each_is(w, each, at, v, is)) by {
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, each,
                    #[trigger] here.element(i as nat, "t"@, listed(v)[i]), is(listed(v)[i])) by {
                    assert(worth(w, t, here.element(i as nat, "t"@, listed(v)[i]), listed(v)[i]));
                }
            }
        }
    }
    r
}

/// Whether an address is in one of some networks. An IPv4 address is the IPv6
/// one it maps to. `sure` says that the value is an address and no text.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, in_one_of(w.env, w.module.tokenizers, v, views(networks@), sure)),
)]
pub fn in_networks(of: &Term, networks: Vec<String>, sure: bool) -> Predicate {
    let all = named(&networks);
    if sure {
        return addressed(of, &all);
    }
    let t = element();
    let each = addressed(&t, &all);
    let r = only_of(&Val::new(of.again(), Ty::Unknown), "ip", each);
    proof! {
        reveal_strlit("ip");
        reveal_strlit("missing");
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, in_one_of(w.env, w.module.tokenizers, v, views(networks@), sure)) by {
            let is = in_some(w.env, w.module.tokenizers, views(networks@));
            assert(each_is(w, each, at, v, is)) by {
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, each,
                    #[trigger] here.element(i as nat, "t"@, listed(v)[i]), is(listed(v)[i])) by {
                    assert(worth(w, t, here.element(i as nat, "t"@, listed(v)[i]), listed(v)[i]));
                }
            }
        }
    }
    r
}

/// Whether an address is in one of the networks a module names.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Cidr, Case::Exact, v, texts(views(all@)))),
)]
fn addressed(of: &Term, all: &[String]) -> Predicate {
    let mut values: Vec<Term> = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= all.len(),
            values.len() == i,
            forall|k: int, x: means::Term| 0 <= k < i && #[trigger] says_term(values@[k].formal(), x) ==> x == means::Term::Const(Value::Str(all@[k]@)),
        decreases all.len() - i
    ))]
    while i < all.len() {
        values.push(Term::text(&all[i]));
        i += 1;
    }
    let own = of.again();
    proof_decl! { let ghost given = values@; }
    let r = test(own, Op::Cidr, values);
    proof! {
        let says_all = texts(views(all@));
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, one_meets(w.env, w.module.tokenizers, means::Op::Cidr, Case::Exact, v, says_all)) by {
            assert(worth(w, own, at, v));
            assert forall|k: int| 0 <= k < given.len() implies worth(w, #[trigger] given[k], at, says_all[k]) && !(says_all[k] is List) by {
                lemma_text_worth(w, given[k], at, all@[k]@);
            }
            assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(w, p, at, one_meets(w.env, w.module.tokenizers, means::Op::Cidr, Case::Exact, v, says_all)) by {
                lemma_tests_tell(w, p, own, Op::Cidr, given, at, v, says_all);
            }
        }
    }
    r
}

/// The networks a module names for some.
#[verus_spec(r =>
    ensures
        views(r@) == indexed::networks(views(of@)),
)]
fn named(of: &[String]) -> Vec<String> {
    let mut all: Vec<String> = Vec::new();
    let (mut every, mut i) = (false, 0);
    proof_decl! { let ghost own = views(of@).map_values(|one: Seq<char>| own_address(one)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= of.len(),
            own == views(of@).map_values(|one: Seq<char>| own_address(one)),
            views(all@) =~= indexed::with_mapped(own.take(i as int)),
            every == exists|k: int| 0 <= k < views(all@).len() && has_every_ipv4_in(#[trigger] views(all@)[k]),
        decreases of.len() - i
    ))]
    while i < of.len() {
        // `::ffff:10.0.0.1` is `10.0.0.1`.
        let one = as_own(&of[i]);
        let mapped = as_mapped(&one);
        proof_decl! { let ghost (before, more, was) = (views(all@), one@, every); }
        proof! {
            assert(more == own[i as int]);
            let now = own.take(i + 1);
            assert(now.drop_last() =~= own.take(i as int));
            assert(now.last() == more);
        }
        if every_ipv4(&one) {
            every = true;
        }
        all.push(one);
        proof! { assert(views(all@) =~= before.push(more)); }
        if let Some(mapped) = mapped {
            proof_decl! { let ghost pushed = views(all@); }
            if every_ipv4(&mapped) {
                every = true;
            }
            all.push(mapped);
            proof! { assert(views(all@) =~= pushed.push(mapped_to(more)->0)); }
        }
        proof! {
            let after = views(all@);
            let n = before.len() as int;
            assert(after =~= before.push(more) + indexed::some(mapped_to(more)));
            assert(after =~= indexed::with_mapped(own.take(i + 1)));
            assert forall|k: int| 0 <= k < n implies after[k] == before[k] by {}
            assert(after[n] == more);
            if mapped_to(more) is Some {
                assert(after[n + 1] == mapped_to(more)->0);
                assert(after.len() == n + 2);
            } else {
                assert(after.len() == n + 1);
            }
            let found = exists|k: int| 0 <= k < after.len() && has_every_ipv4_in(#[trigger] after[k]);
            if found {
                let k = choose|k: int| 0 <= k < after.len() && has_every_ipv4_in(#[trigger] after[k]);
                if k < n {
                    assert(has_every_ipv4_in(before[k]));
                }
            }
            if was {
                let k = choose|k: int| 0 <= k < before.len() && has_every_ipv4_in(#[trigger] before[k]);
                assert(has_every_ipv4_in(after[k]));
            }
            assert(every == found);
        }
        i += 1;
    }
    proof! { assert(own.take(own.len() as int) =~= own); }
    if every {
        proof_decl! { let ghost kept = views(all@); }
        all.push("0.0.0.0/0".to_owned());
        proof! { assert(views(all@) =~= kept.push("0.0.0.0/0"@)); }
    }
    all
}

/// Whether a value is what a literal stands for beside it.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(readings@, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(readings@, ss) && worth(w, of.term, at, v) ==> true_when(w, r, at, is_literal(w.env, w.module.tokenizers, v, of.ty, itself(literal.means()), ss)),
)]
pub fn equal(of: &Val, literal: &Literal, readings: Vec<Reading>) -> Predicate {
    let mut values: Vec<Term> = Vec::new();
    let mut tests: Vec<Predicate> = Vec::new();
    proof_decl! {
        let ghost given = readings@;
        let ghost is = equal_is(of.ty, itself(literal.means()));
        // Which reading each is of.
        let ghost mut valued: Seq<int> = Seq::empty();
        let ghost mut tested: Seq<int> = Seq::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            plainly(of.term.formal()),
            is == equal_is(of.ty, itself(literal.means())),
            values.len() == valued.len(),
            tests.len() == tested.len(),
            forall|k: int| 0 <= k < valued.len() ==> 0 <= (#[trigger] valued[k]) < iter.index() && given[valued[k]] == Reading::Value(values@[k]),
            forall|k: int| 0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < iter.index() && right(of.term, given[tested[k]], tests@[k], is),
            forall|j: int| 0 <= j < iter.index() ==> (#[trigger] given[j]) is Version || given[j] is Beyond || valued.contains(j) || tested.contains(j),
    ))]
    for reading in readings {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! {
            assert(given[n] == reading);
            lemma_one_more(valued, n);
            lemma_one_more(tested, n);
        }
        if let Reading::Value(value) = reading {
            values.push(value);
            proof! { valued = valued.push(n); }
        } else if let Some(one) = other(of, literal, reading) {
            tests.push(one);
            proof! { tested = tested.push(n); }
        }
    }
    proof_decl! { let ghost (some, all) = (values@, tests@); }
    if values.is_empty() {
        let r = any_of(tests);
        proof! { lemma_equal(*of, *literal, given, some, all, valued, tested, r, of.term, r, all); }
        return r;
    }
    let own = of.term.again();
    let first = test(own, Op::Eq(None), values);
    tests.insert(0, first);
    proof_decl! { let ghost parts = tests@; }
    let r = any_of(tests);
    proof! {
        assert(parts =~= seq![first] + all);
        lemma_equal(*of, *literal, given, some, all, valued, tested, r, own, first, parts);
    }
    r
}

/// Whether a value is what a reading of a literal is, but for one that is a value
/// of the field's type. `None` for one that no value is.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
        !(reading is Value),
    ensures
        r is None ==> reading is Version || reading is Beyond,
        r matches Some(p) ==> right(of.term, reading, p, equal_is(of.ty, itself(literal.means()))),
)]
fn other(of: &Val, literal: &Literal, reading: Reading) -> Option<Predicate> {
    proof! {
        reveal(stands);
        reveal(right);
    }
    match reading {
        Reading::Value(_) | Reading::Version | Reading::Beyond(_) => None,
        Reading::Network(network) => {
            let all = vec![network];
            proof! { assert(views(all@) =~= seq![network@]); }
            Some(in_networks(&of.term, all, matches!(of.ty, Ty::Ip)))
        }
        Reading::Span(from, to) => Some(during(&of.term, from, to)),
        Reading::Moment(_) | Reading::Unread => Some(boxed_by_index("==", of, literal)),
    }
}

/// Whether some value of a field is from one time to another, that one left out.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) ==> true_when(w, r, at, some_value(v, within(w.env, w.module.tokenizers, from as int, to as int))),
)]
pub(crate) fn during(of: &Term, from: i64, to: i64) -> Predicate {
    let (t, start, end) = (element(), time(from), time(to));
    let (after, before) = (beside(&t, Op::Ge, start), beside(&t, Op::Lt, end));
    let each = Predicate::all(vec![after, before]);
    let r = some_is(of, each);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, *of, at, v) implies true_when(w, r, at, some_value(v, within(w.env, w.module.tokenizers, from as int, to as int))) by {
            let is = within(w.env, w.module.tokenizers, from as int, to as int);
            assert(each_is(w, each, at, v, is)) by {
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, each,
                    #[trigger] here.element(i as nat, "t"@, listed(v)[i]), is(listed(v)[i])) by {
                    let (s, x) = (here.element(i as nat, "t"@, listed(v)[i]), listed(v)[i]);
                    assert(worth(w, t, s, x));
                    assert(worth(w, start, s, Value::Time(from as int)));
                    assert(worth(w, end, s, Value::Time(to as int)));
                    lemma_both(w, each, after, before, s,
                        compared(w.env, w.module.tokenizers, means::Op::Ge, x, Value::Time(from as int)),
                        compared(w.env, w.module.tokenizers, means::Op::Lt, x, Value::Time(to as int)));
                }
            }
        }
    }
    r
}

/// Whether a value is before or after a literal.
///
/// `why` says why the order is open where the literal may be a version.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
    ensures
        forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(readings@, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(readings@, ss) && worth(w, of.term, at, v) ==> true_when(w, r, at, is_ranged(w.env, w.module.tokenizers, Value::Time(w.run.now), v, of.ty, order, itself(literal.means()), ss, second(w.env, why.name()))),
)]
pub fn ordered(
    of: &Val,
    order: Order,
    literal: &Literal,
    readings: Vec<Reading>,
    why: &Unknown,
) -> Predicate {
    let mut tests: Vec<Predicate> = Vec::new();
    let mut version = false;
    proof_decl! {
        let ghost given = readings@;
        let ghost lit = itself(literal.means());
        let ghost is = order_is(of.ty, order, lit);
        let ghost mut tested: Seq<int> = Seq::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant
            iter.seq() == given,
            plainly(of.term.formal()),
            is == order_is(of.ty, order, itself(literal.means())),
            tests.len() == tested.len(),
            forall|k: int| 0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < iter.index() && right(of.term, given[tested[k]], tests@[k], is),
            forall|j: int| 0 <= j < iter.index() ==> (#[trigger] given[j]) is Version || none_is(given[j], order) || tested.contains(j),
            version == exists|j: int| 0 <= j < iter.index() && (#[trigger] given[j]) is Version,
    ))]
    for reading in readings {
        proof_decl! { let ghost n = iter.index() as int; }
        proof! {
            assert(given[n] == reading);
            lemma_one_more(tested, n);
        }
        if matches!(reading, Reading::Version) {
            version = true;
        } else if let Some(one) = ranged(of, order, literal, reading) {
            tests.push(one);
            proof! { tested = tested.push(n); }
        }
    }
    proof_decl! { let ghost parts = tests@; }
    let plain = any_of(tests);
    proof! {
        assert forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(given, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(given, ss) && worth(w, of.term, at, v) implies true_when(w, plain, at, some_beside(w, v, of.ty, order, lit, ss)) && version == exists|i: int| 0 <= i < ss.len() && #[trigger] ss[i] is Version by {
            lemma_ordered(*of, order, lit, given, parts, tested, plain, ss, w, at, v);
        }
    }
    if !version {
        return plain;
    }
    let whole = boxed(order.sign(), &of.term, literal);
    if matches!(of.ty, Ty::Version) {
        return whole;
    }
    let r = Predicate::open(why, plain, whole);
    proof! {
        assert forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(given, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(given, ss) && worth(w, of.term, at, v) implies true_when(w, r, at, is_ranged(w.env, w.module.tokenizers, Value::Time(w.run.now), v, of.ty, order, lit, ss, second(w.env, why.name()))) by {
            assert(asked(w.env, sign_of(order), lit)(v) == says_so(w.env, sign_of(order), seq![v, lit]));
            lemma_either(w, r, at, *why, plain, whole, some_beside(w, v, of.ty, order, lit, ss), says_so(w.env, sign_of(order), seq![v, lit]));
        }
    }
    r
}

/// Whether a value is before or after what a reading of a literal is. `None` for a
/// version, and for a time that none is so beside.
#[verus_spec(r =>
    requires
        plainly(of.term.formal()),
        !(reading is Version),
    ensures
        r is None ==> none_is(reading, order),
        r matches Some(p) ==> right(of.term, reading, p, order_is(of.ty, order, itself(literal.means()))),
)]
fn ranged(of: &Val, order: Order, literal: &Literal, reading: Reading) -> Option<Predicate> {
    proof! {
        reveal(stands);
        reveal(right);
    }
    Some(match reading {
        Reading::Version => return None,
        Reading::Beyond(after) => {
            if after != matches!(order, Order::Lt | Order::Le) {
                return None;
            }
            a_time(of)
        }
        Reading::Value(value) => {
            let r = beside(&of.term, order.op(), value);
            proof! {
                assert forall|s: Stands, w: World, at: Scope, v: Value|
                    #![trigger stands(reading, s), worth(w, of.term, at, v)]
                    admits(w.module, w.env) && stands(reading, s) && worth(w, of.term, at, v) implies true_when(w, r, at, order_is(of.ty, order, itself(literal.means()))(w, v, s)) by {
                    assert(worth(w, value, at, s->Value_0));
                }
            }
            r
        }
        Reading::Moment(when) => {
            let r = beside(&of.term, order.op(), when);
            proof! {
                assert forall|s: Stands, w: World, at: Scope, v: Value|
                    #![trigger stands(reading, s), worth(w, of.term, at, v)]
                    admits(w.module, w.env) && stands(reading, s) && worth(w, of.term, at, v) implies true_when(w, r, at, order_is(of.ty, order, itself(literal.means()))(w, v, s)) by {
                    let now = Value::Time(w.run.now);
                    lemma_moved(now, s->Moment_0);
                    assert(worth(w, when, at, indexed::moved(now, s->Moment_0)));
                }
            }
            r
        }
        // After a day is after its last moment, and before it before its first.
        Reading::Span(from, to) => match order {
            Order::Lt => beside_time(&of.term, Op::Lt, from),
            Order::Le => beside_time(&of.term, Op::Lt, to),
            Order::Gt => beside_time(&of.term, Op::Ge, to),
            Order::Ge => beside_time(&of.term, Op::Ge, from),
        },
        Reading::Network(_) if matches!(of.ty, Ty::Unknown) => {
            proof! {
                reveal_strlit("ip");
                reveal_strlit("missing");
            }
            boxed_of(order.sign(), of, "ip", literal)
        }
        Reading::Network(_) => boxed(order.sign(), &of.term, literal),
        Reading::Unread => boxed_by_index(order.sign(), of, literal),
    })
}

/// Whether some value of a field is a time.
#[verus_spec(r =>
    ensures
        forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of.term, at, v) ==> true_when(w, r, at, of_type(v, "time"@, anything())),
)]
fn a_time(of: &Val) -> Predicate {
    proof! {
        reveal_strlit("time");
        reveal_strlit("missing");
    }
    let any = Predicate::literal(Truth::True);
    let r = only_of(of, "time", any);
    proof! {
        assert forall|w: World, at: Scope, v: Value| #[trigger] worth(w, of.term, at, v) implies true_when(w, r, at, of_type(v, "time"@, anything())) by {
            assert(each_is(w, any, at, v, anything())) by {
                assert forall|i: int, here: Scope| 0 <= i < listed(v).len() && alike(here, at) implies true_when(w, any,
                    #[trigger] here.element(i as nat, "t"@, listed(v)[i]), anything()(listed(v)[i])) by {
                    lemma_literal_tells(w, Truth::True, here.element(i as nat, "t"@, listed(v)[i]));
                }
            }
        }
    }
    r
}

verus! {

/// The operator of the definition that a plain one is, which has no option.
pub open spec fn meant(op: Op) -> Option<means::Op> {
    match op {
        Op::Eq(None) => Some(means::Op::Eq),
        Op::Lt => Some(means::Op::Lt),
        Op::Le => Some(means::Op::Le),
        Op::Gt => Some(means::Op::Gt),
        Op::Ge => Some(means::Op::Ge),
        Op::Cidr => Some(means::Op::Cidr),
        _ => None,
    }
}

/// What a value has to be for a reading of a literal beside a field.
#[cfg(verus_keep_ghost)]
pub type Is = spec_fn(World, Value, Stands) -> bool;

/// To be one that it is of.
spec fn equal_is(ty: Ty, literal: Value) -> Is {
    |w: World, v: Value, s: Stands| is_one(w.env, w.module.tokenizers, v, ty, literal, s)
}

/// To be before or after it.
spec fn order_is(ty: Ty, order: Order, literal: Value) -> Is {
    |w: World, v: Value, s: Stands|
        is_beside(w.env, w.module.tokenizers, Value::Time(w.run.now), v, ty, order, literal, s)
}

/// Whether a predicate holds when a field's value is what a reading asks.
#[verifier::opaque]
spec fn right(of: Term, reading: Reading, p: Predicate, is: Is) -> bool {
    forall|s: Stands, w: World, at: Scope, v: Value|
        #![trigger stands(reading, s), worth(w, of, at, v)]
        admits(w.module, w.env) && stands(reading, s) && worth(w, of, at, v) ==> true_when(
            w,
            p,
            at,
            is(w, v, s),
        )
}

/// What is one of some is one of them and one more.
proof fn lemma_one_more(of: Seq<int>, n: int)
    ensures
        of.push(n).contains(n),
        forall|j: int| #[trigger] of.contains(j) ==> of.push(n).contains(j),
{
    assert(of.push(n)[of.len() as int] == n);
    assert forall|j: int| #[trigger] of.contains(j) implies of.push(n).contains(j) by {
        assert(of.push(n)[of.index_of(j)] == j);
    }
}

/// The one test of the values.
proof fn lemma_equal_values(
    of: Val,
    lit: Value,
    given: Seq<Reading>,
    some: Seq<Term>,
    valued: Seq<int>,
    own: Term,
    first: Predicate,
    ss: Seq<Stands>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        some.len() == valued.len(),
        forall|k: int|
            0 <= k < valued.len() ==> 0 <= (#[trigger] valued[k]) < given.len() && given[valued[k]]
                == Reading::Value(some[k]),
        some.len() > 0 ==> own.formal() == of.term.formal(),
        some.len() > 0 ==> forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> tests(p, own, Op::Eq(None), some),
        all_stand(given, ss),
        worth(w, of.term, at, v),
    ensures
        ({
            let xs = Seq::new(some.len(), |k: int| ss[valued[k]]->Value_0);
            let one = one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, xs);
            &&& some.len() > 0 ==> true_when(w, first, at, one)
            &&& one == exists|k: int|
                0 <= k < xs.len() && is_one(
                    w.env,
                    w.module.tokenizers,
                    v,
                    of.ty,
                    lit,
                    ss[#[trigger] valued[k]],
                )
        }),
{
    let xs = Seq::new(some.len(), |k: int| ss[valued[k]]->Value_0);
    let (e, names) = (w.env, w.module.tokenizers);
    let one = one_meets(e, names, means::Op::Eq, Case::Exact, v, xs);
    assert forall|k: int| 0 <= k < some.len() implies worth(w, #[trigger] some[k], at, xs[k]) && !(
    xs[k] is List) && ss[valued[k]] == Stands::Value(xs[k]) by {
        assert(stands(given[valued[k]], ss[valued[k]]));
        reveal(stands);
    }
    lemma_one_value(e, names, v, xs);
    if one {
        let k = choose|k: int|
            0 <= k < xs.len() && compared(e, names, means::Op::Eq, v, #[trigger] xs[k]);
        assert(some[k] == some[k]);
        assert(is_one(e, names, v, of.ty, lit, ss[valued[k]]));
    }
    if exists|k: int|
        0 <= k < xs.len() && is_one(e, names, v, of.ty, lit, ss[#[trigger] valued[k]]) {
        let k = choose|k: int|
            0 <= k < xs.len() && is_one(e, names, v, of.ty, lit, ss[#[trigger] valued[k]]);
        assert(some[k] == some[k]);
        assert(compared(e, names, means::Op::Eq, v, xs[k]));
    }
    if some.len() > 0 {
        assert(worth(w, own, at, v));
        assert forall|p: means::Predicate| #[trigger] says(first.formal(), p) implies tells(
            w,
            p,
            at,
            one,
        ) by {
            lemma_tests_tell(w, p, own, Op::Eq(None), some, at, v, xs);
        }
    }
}

/// The tests of what is no value.
proof fn lemma_equal_tests(
    of: Val,
    lit: Value,
    given: Seq<Reading>,
    all: Seq<Predicate>,
    tested: Seq<int>,
    ss: Seq<Stands>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        all.len() == tested.len(),
        forall|k: int|
            0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < given.len() && right(
                of.term,
                given[tested[k]],
                all[k],
                equal_is(of.ty, lit),
            ),
        admits(w.module, w.env),
        all_stand(given, ss),
        worth(w, of.term, at, v),
    ensures
        forall|k: int|
            0 <= k < all.len() ==> true_when(
                w,
                #[trigger] all[k],
                at,
                is_one(w.env, w.module.tokenizers, v, of.ty, lit, ss[tested[k]]),
            ),
{
    assert forall|k: int| 0 <= k < all.len() implies true_when(
        w,
        #[trigger] all[k],
        at,
        is_one(w.env, w.module.tokenizers, v, of.ty, lit, ss[tested[k]]),
    ) by {
        assert(stands(given[tested[k]], ss[tested[k]]));
        assert(right(of.term, given[tested[k]], all[k], equal_is(of.ty, lit)));
        reveal(right);
    }
}

/// No value is a version or past every time.
proof fn lemma_never_one(e: Env, own: Map<Text, Text>, v: Value, ty: Ty, lit: Value, s: Stands)
    requires
        s is Version || s is Beyond,
    ensures
        !is_one(e, own, v, ty, lit, s),
{
}

/// Which tests there are, together, for one row.
proof fn lemma_equal_at(
    of: Val,
    literal: Literal,
    given: Seq<Reading>,
    some: Seq<Term>,
    all: Seq<Predicate>,
    valued: Seq<int>,
    tested: Seq<int>,
    r: Predicate,
    own: Term,
    first: Predicate,
    parts: Seq<Predicate>,
    ss: Seq<Stands>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        some.len() == valued.len(),
        all.len() == tested.len(),
        forall|k: int|
            0 <= k < valued.len() ==> 0 <= (#[trigger] valued[k]) < given.len() && given[valued[k]]
                == Reading::Value(some[k]),
        forall|k: int|
            0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < given.len() && right(
                of.term,
                given[tested[k]],
                all[k],
                equal_is(of.ty, itself(literal.means())),
            ),
        forall|j: int|
            0 <= j < given.len() ==> (#[trigger] given[j]) is Version || given[j] is Beyond
                || valued.contains(j) || tested.contains(j),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, parts),
        parts == if some.len() > 0 {
            seq![first] + all
        } else {
            all
        },
        some.len() > 0 ==> own.formal() == of.term.formal(),
        some.len() > 0 ==> forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> tests(p, own, Op::Eq(None), some),
        admits(w.module, w.env),
        all_stand(given, ss),
        worth(w, of.term, at, v),
    ensures
        true_when(
            w,
            r,
            at,
            is_literal(w.env, w.module.tokenizers, v, of.ty, itself(literal.means()), ss),
        ),
{
    hide(is_one);
    hide(one_meets);
    let lit = itself(literal.means());
    let is = |i: int| is_one(w.env, w.module.tokenizers, v, of.ty, lit, ss[i]);
    let xs = Seq::new(some.len(), |k: int| ss[valued[k]]->Value_0);
    let one = one_meets(w.env, w.module.tokenizers, means::Op::Eq, Case::Exact, v, xs);
    let later = tested.map_values(is);
    let hold = if some.len() > 0 {
        seq![one] + later
    } else {
        later
    };
    let found = is_literal(w.env, w.module.tokenizers, v, of.ty, lit, ss);
    lemma_equal_values(of, lit, given, some, valued, own, first, ss, w, at, v);
    lemma_equal_tests(of, lit, given, all, tested, ss, w, at, v);
    assert((exists|k: int| 0 <= k < hold.len() && hold[k]) == found) by {
        lemma_none(given, ss);
        assert forall|j: int| 0 <= j < ss.len() && (ss[j] is Version || ss[j] is Beyond) implies !(
        #[trigger] is(j)) by {
            lemma_never_one(w.env, w.module.tokenizers, v, of.ty, lit, ss[j]);
        }
        assert forall|j: int| 0 <= j < ss.len() implies !(#[trigger] is(j)) || valued.contains(j)
            || tested.contains(j) by {
            let reading = given[j];
            assert(reading is Version == ss[j] is Version);
        }
        assert(one == exists|k: int| 0 <= k < xs.len() && is(#[trigger] valued[k])) by {
            if one {
                let k = choose|k: int|
                    0 <= k < xs.len() && is_one(
                        w.env,
                        w.module.tokenizers,
                        v,
                        of.ty,
                        lit,
                        ss[#[trigger] valued[k]],
                    );
                assert(is(valued[k]));
            }
        }
        lemma_found(ss, is, given, valued, tested, xs, one, some.len() > 0, hold);
        if found {
            let j = choose|j: int|
                0 <= j < ss.len() && is_one(
                    w.env,
                    w.module.tokenizers,
                    v,
                    of.ty,
                    lit,
                    #[trigger] ss[j],
                );
            assert(is(j));
        }
    }
    assert forall|k: int| 0 <= k < parts.len() implies true_when(
        w,
        #[trigger] parts[k],
        at,
        hold[k],
    ) by {
        if some.len() == 0 {
            assert(parts[k] == all[k]);
        } else if k > 0 {
            assert(parts[k] == all[k - 1]);
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        found,
    ) by {
        lemma_one_of_tells(w, p, parts, at, hold);
    }
}

/// The parts of `equal`, together.
proof fn lemma_equal(
    of: Val,
    literal: Literal,
    given: Seq<Reading>,
    some: Seq<Term>,
    all: Seq<Predicate>,
    valued: Seq<int>,
    tested: Seq<int>,
    r: Predicate,
    own: Term,
    first: Predicate,
    parts: Seq<Predicate>,
)
    requires
        some.len() == valued.len(),
        all.len() == tested.len(),
        forall|k: int|
            0 <= k < valued.len() ==> 0 <= (#[trigger] valued[k]) < given.len() && given[valued[k]]
                == Reading::Value(some[k]),
        forall|k: int|
            0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < given.len() && right(
                of.term,
                given[tested[k]],
                all[k],
                equal_is(of.ty, itself(literal.means())),
            ),
        forall|j: int|
            0 <= j < given.len() ==> (#[trigger] given[j]) is Version || given[j] is Beyond
                || valued.contains(j) || tested.contains(j),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, parts),
        parts == if some.len() > 0 {
            seq![first] + all
        } else {
            all
        },
        some.len() > 0 ==> own.formal() == of.term.formal(),
        some.len() > 0 ==> forall|p: means::Predicate| #[trigger]
            says(first.formal(), p) ==> tests(p, own, Op::Eq(None), some),
    ensures
        forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
            #![trigger all_stand(given, ss), worth(w, of.term, at, v)]
            admits(w.module, w.env) && all_stand(given, ss) && worth(w, of.term, at, v)
                ==> true_when(
                w,
                r,
                at,
                is_literal(w.env, w.module.tokenizers, v, of.ty, itself(literal.means()), ss),
            ),
{
    let lit = itself(literal.means());
    assert forall|ss: Seq<Stands>, w: World, at: Scope, v: Value|
        #![trigger all_stand(given, ss), worth(w, of.term, at, v)]
        admits(w.module, w.env) && all_stand(given, ss) && worth(
            w,
            of.term,
            at,
            v,
        ) implies true_when(
        w,
        r,
        at,
        is_literal(w.env, w.module.tokenizers, v, of.ty, lit, ss),
    ) by {
        lemma_equal_at(
            of,
            literal,
            given,
            some,
            all,
            valued,
            tested,
            r,
            own,
            first,
            parts,
            ss,
            w,
            at,
            v,
        );
    }
}

/// What some readings are, for those that no value is.
proof fn lemma_none(given: Seq<Reading>, ss: Seq<Stands>)
    requires
        all_stand(given, ss),
    ensures
        forall|j: int|
            0 <= j < ss.len() ==> (((#[trigger] given[j]) is Version) == (ss[j] is Version)) && ((
            given[j] is Beyond) == (ss[j] is Beyond)) && (given[j] matches Reading::Beyond(after)
                ==> ss[j] == Stands::Beyond(after)),
{
    reveal(stands);
}

/// The parts of `ordered`, together.
proof fn lemma_ordered(
    of: Val,
    order: Order,
    lit: Value,
    given: Seq<Reading>,
    parts: Seq<Predicate>,
    tested: Seq<int>,
    r: Predicate,
    ss: Seq<Stands>,
    w: World,
    at: Scope,
    v: Value,
)
    requires
        parts.len() == tested.len(),
        forall|k: int|
            0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < given.len() && right(
                of.term,
                given[tested[k]],
                parts[k],
                order_is(of.ty, order, lit),
            ),
        forall|j: int|
            0 <= j < given.len() ==> (#[trigger] given[j]) is Version || none_is(given[j], order)
                || tested.contains(j),
        forall|p: means::Predicate| #[trigger] says(r.formal(), p) ==> one_of(p, parts),
        admits(w.module, w.env),
        all_stand(given, ss),
        worth(w, of.term, at, v),
    ensures
        true_when(w, r, at, some_beside(w, v, of.ty, order, lit, ss)),
        (exists|j: int| 0 <= j < given.len() && (#[trigger] given[j]) is Version) == (exists|j: int|

            0 <= j < ss.len() && (#[trigger] ss[j]) is Version),
{
    let is = |i: int| order_is(of.ty, order, lit)(w, v, ss[i]);
    let hold = tested.map_values(is);
    assert forall|k: int| 0 <= k < parts.len() implies true_when(
        w,
        #[trigger] parts[k],
        at,
        hold[k],
    ) by {
        assert(stands(given[tested[k]], ss[tested[k]]));
        assert(right(of.term, given[tested[k]], parts[k], order_is(of.ty, order, lit)));
        reveal(right);
    }
    lemma_none(given, ss);
    lemma_beside(given, ss, is, tested, order);
    assert((exists|j: int| 0 <= j < ss.len() && #[trigger] is(j)) == some_beside(
        w,
        v,
        of.ty,
        order,
        lit,
        ss,
    )) by {
        if some_beside(w, v, of.ty, order, lit, ss) {
            let j = choose|j: int|
                0 <= j < ss.len() && is_beside(
                    w.env,
                    w.module.tokenizers,
                    Value::Time(w.run.now),
                    v,
                    of.ty,
                    order,
                    lit,
                    #[trigger] ss[j],
                );
            assert(is(j));
        }
    }
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        some_beside(w, v, of.ty, order, lit, ss),
    ) by {
        lemma_one_of_tells(w, p, parts, at, hold);
    }
}

/// Whether no value is so beside a reading: a time past them all.
spec fn none_is(reading: Reading, order: Order) -> bool {
    match reading {
        Reading::Beyond(after) => after != (order is Lt || order is Le),
        _ => false,
    }
}

/// Whether a predicate says of each value of a field if it is so.
pub open spec fn each_is(
    w: World,
    each: Predicate,
    at: Scope,
    v: Value,
    is: spec_fn(Value) -> bool,
) -> bool {
    forall|i: int, here: Scope|
        0 <= i < listed(v).len() && alike(here, at) ==> true_when(
            w,
            each,
            #[trigger] here.element(i as nat, "t"@, listed(v)[i]),
            is(listed(v)[i]),
        )
}

/// Whether a value is beside one of the readings.
pub open spec fn some_beside(
    w: World,
    v: Value,
    ty: Ty,
    order: Order,
    literal: Value,
    ss: Seq<Stands>,
) -> bool {
    exists|i: int|
        0 <= i < ss.len() && is_beside(
            w.env,
            w.module.tokenizers,
            Value::Time(w.run.now),
            v,
            ty,
            order,
            literal,
            #[trigger] ss[i],
        )
}

/// Both of two.
proof fn lemma_both(
    w: World,
    r: Predicate,
    a: Predicate,
    b: Predicate,
    at: Scope,
    one: bool,
    other: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::All(ps) && each_says(
                seq![a, b],
                ps,
            )),
        true_when(w, a, at, one),
        true_when(w, b, at, other),
    ensures
        true_when(w, r, at, one && other),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        one && other,
    ) by {
        let (ps, of, hold) = (p->All_0, seq![a, b], seq![one, other]);
        assert(says(of[0].formal(), ps[0]) && says(of[1].formal(), ps[1]));
        lemma_all_tells(w, ps, at, hold);
        assert((forall|i: int| 0 <= i < hold.len() ==> hold[i]) == (one && other)) by {
            assert(hold[0] == one && hold[1] == other);
        }
    }
}

/// One of two, as the environment takes.
pub proof fn lemma_either(
    w: World,
    r: Predicate,
    at: Scope,
    why: Unknown,
    a: Predicate,
    b: Predicate,
    one: bool,
    other: bool,
)
    requires
        forall|p: means::Predicate| #[trigger]
            says(r.formal(), p) ==> (p matches means::Predicate::Open(of) && opens(
                of,
                why,
                a.formal(),
                b.formal(),
            )),
        true_when(w, a, at, one),
        true_when(w, b, at, other),
    ensures
        true_when(
            w,
            r,
            at,
            if second(w.env, why.name()) {
                other
            } else {
                one
            },
        ),
{
    assert forall|p: means::Predicate| #[trigger] says(r.formal(), p) implies tells(
        w,
        p,
        at,
        if second(w.env, why.name()) {
            other
        } else {
            one
        },
    ) by {
        lemma_open_tells(w, p->Open_0, at, one, other);
    }
}

/// The type of an element.
proof fn lemma_kind(w: World, kind: Term, of: Term, at: Scope, v: Value)
    requires
        forall|x: means::Term| #[trigger]
            says_term(kind.formal(), x) ==> (x matches means::Term::Call(f, xs, false) && terms_say(
                each(seq![of]),
                xs,
            ) && says_function(call_json("type_of"@, each(seq![of])), f)),
        worth(w, of, at, v),
    ensures
        worth(w, kind, at, type_said(v)),
{
    assert forall|x: means::Term| #[trigger] says_term(kind.formal(), x) implies gives(
        w,
        x,
        at,
        type_said(v),
    ) by {
        let (f, xs) = (x->Call_0, x->Call_1);
        lemma_known("type_of"@, each(seq![of]), f);
        let all = each(seq![of])->List_0;
        assert(all.len() == 1 && all[0] == of.formal());
        lemma_type_gives(w, xs, at, v);
    }
}

/// To be of a type is to have its name.
proof fn lemma_is_kind(e: Env, own: Map<Text, Text>, v: Value, word: Text)
    requires
        word != "missing"@,
    ensures
        compared(e, own, means::Op::Eq, type_said(v), Value::Str(word)) == (type_name(v) == word),
{
    let (a, b) = (type_said(v), seq![Value::Str(word)]);
    let p = plain(means::Op::Eq, Case::Exact);
    if v is Missing {
        assert(listed(one(a))[0] is Missing);
        assert(type_name(v) == "missing"@);
    } else {
        assert(listed(one(a)) =~= seq![Value::Str(type_name(v))]);
        assert((compare(e, own, p, listed(one(a))[0], b[0]) is True) == (type_name(v) == word));
    }
}

/// A time that is moved is no list.
proof fn lemma_moved(now: Value, by: Seq<(bool, int)>)
    requires
        now is Time,
    ensures
        !(indexed::moved(now, by) is List),
{
}

/// To be one of some is to be one of them.
proof fn lemma_one_value(e: Env, own: Map<Text, Text>, v: Value, xs: Seq<Value>)
    ensures
        one_meets(e, own, means::Op::Eq, Case::Exact, v, xs) == exists|k: int|
            0 <= k < xs.len() && compared(e, own, means::Op::Eq, v, #[trigger] xs[k]),
{
    let p = plain(means::Op::Eq, Case::Exact);
    let all = listed(one(v));
    if one_meets(e, own, means::Op::Eq, Case::Exact, v, xs) {
        let (i, j) = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < xs.len() && #[trigger] compare(
                e,
                own,
                p,
                all[i],
                xs[j],
            ) is True;
        assert(compare(e, own, p, all[i], seq![xs[j]][0]) is True);
        assert(compared(e, own, means::Op::Eq, v, xs[j]));
    }
    if exists|k: int| 0 <= k < xs.len() && compared(e, own, means::Op::Eq, v, #[trigger] xs[k]) {
        let k = choose|k: int|
            0 <= k < xs.len() && compared(e, own, means::Op::Eq, v, #[trigger] xs[k]);
        let i = choose|i: int, j: int|
            0 <= i < all.len() && 0 <= j < 1 && #[trigger] compare(
                e,
                own,
                p,
                all[i],
                seq![xs[k]][j],
            ) is True;
        assert(compare(e, own, p, all[i.0], xs[k]) is True);
    }
}

/// Every reading is a value, has a test, or is of nothing.
proof fn lemma_found(
    ss: Seq<Stands>,
    is: spec_fn(int) -> bool,
    given: Seq<Reading>,
    valued: Seq<int>,
    tested: Seq<int>,
    xs: Seq<Value>,
    one: bool,
    first: bool,
    hold: Seq<bool>,
)
    requires
        ss.len() == given.len(),
        first == (valued.len() > 0),
        xs.len() == valued.len(),
        one == exists|k: int| 0 <= k < xs.len() && is(#[trigger] valued[k]),
        hold == if first {
            seq![one] + tested.map_values(is)
        } else {
            tested.map_values(is)
        },
        forall|k: int| 0 <= k < valued.len() ==> 0 <= (#[trigger] valued[k]) < ss.len(),
        forall|k: int| 0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < ss.len(),
        forall|j: int|
            0 <= j < ss.len() ==> !(#[trigger] is(j)) || valued.contains(j) || tested.contains(j),
    ensures
        (exists|k: int| 0 <= k < hold.len() && hold[k]) == (exists|j: int|
            0 <= j < ss.len() && #[trigger] is(j)),
{
    let later = tested.map_values(is);
    let from: int = if first {
        1
    } else {
        0
    };
    if exists|k: int| 0 <= k < hold.len() && hold[k] {
        let k = choose|k: int| 0 <= k < hold.len() && hold[k];
        if first && k == 0 {
            let i = choose|i: int| 0 <= i < xs.len() && is(#[trigger] valued[i]);
            assert(is(valued[i]));
        } else {
            assert(hold[k] == later[k - from]);
            assert(is(tested[k - from]));
        }
    }
    if exists|j: int| 0 <= j < ss.len() && #[trigger] is(j) {
        let j = choose|j: int| 0 <= j < ss.len() && #[trigger] is(j);
        if valued.contains(j) {
            let k = valued.index_of(j);
            assert(is(valued[k]));
            assert(hold[0] == one);
        } else {
            let k = tested.index_of(j);
            assert(later[k]);
            assert(hold[k + from] == later[k]);
        }
    }
}

/// The same for an order.
proof fn lemma_beside(
    given: Seq<Reading>,
    ss: Seq<Stands>,
    is: spec_fn(int) -> bool,
    tested: Seq<int>,
    order: Order,
)
    requires
        all_stand(given, ss),
        forall|j: int| 0 <= j < ss.len() ==> (ss[j] is Version ==> !(#[trigger] is(j))),
        forall|j: int|
            0 <= j < ss.len() ==> ((ss[j] is Beyond && !(ss[j]->Beyond_0 == (order is Lt
                || order is Le))) ==> !(#[trigger] is(j))),
        forall|k: int| 0 <= k < tested.len() ==> 0 <= (#[trigger] tested[k]) < given.len(),
        forall|j: int|
            0 <= j < given.len() ==> (#[trigger] given[j]) is Version || none_is(given[j], order)
                || tested.contains(j),
    ensures
        (exists|k: int| 0 <= k < tested.len() && tested.map_values(is)[k]) == (exists|j: int|
            0 <= j < ss.len() && #[trigger] is(j)),
        (exists|j: int| 0 <= j < given.len() && (#[trigger] given[j]) is Version) == (exists|j: int|

            0 <= j < ss.len() && (#[trigger] ss[j]) is Version),
{
    reveal(stands);
    let hold = tested.map_values(is);
    assert forall|j: int| 0 <= j < ss.len() implies stands(given[j], #[trigger] ss[j]) by {}
    if exists|k: int| 0 <= k < tested.len() && hold[k] {
        let k = choose|k: int| 0 <= k < tested.len() && hold[k];
        assert(is(tested[k]));
    }
    if exists|j: int| 0 <= j < ss.len() && #[trigger] is(j) {
        let j = choose|j: int| 0 <= j < ss.len() && #[trigger] is(j);
        assert(stands(given[j], ss[j]));
        assert(tested.contains(j));
        assert(hold[tested.index_of(j)]);
    }
    if exists|j: int| 0 <= j < given.len() && (#[trigger] given[j]) is Version {
        let j = choose|j: int| 0 <= j < given.len() && (#[trigger] given[j]) is Version;
        assert(ss[j] is Version);
    }
    if exists|j: int| 0 <= j < ss.len() && (#[trigger] ss[j]) is Version {
        let j = choose|j: int| 0 <= j < ss.len() && (#[trigger] ss[j]) is Version;
        assert(given[j] is Version);
    }
}

} // verus!
