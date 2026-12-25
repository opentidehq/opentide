//! What the index of Elasticsearch answers, for the languages that ask it: a
//! field's values beside a literal, which it reads as one of the field's own.
//!
//! What is proved: a box, a test and a choice of several are read as what their
//! names say. How a literal is read beside a field is held to the measured cases
//! of `eql` and `kuery`.

#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
use vstd::prelude::*;

use crate::eql::value::{Literal, Reading};
use crate::esql::value::{Ty, address, has_every_ipv4};
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Unknown, Why};
#[cfg(verus_keep_ghost)]
use crate::made::{
    Reads as _, argument_says, box_says, each, lemma_usual, plainly, says, says_term,
};
#[cfg(verus_keep_ghost)]
use crate::told::{asks, one_of, tests, usual};
use crate::words::{Depends, OnFailure, Repeats, Truth};

/// A value, and its type.
pub struct Val {
    /// What it is.
    pub term: Term,
    /// Its type.
    pub ty: Ty,
}

impl Val {
    /// A term of a type.
    pub const fn new(term: Term, ty: Ty) -> Self {
        Self { term, ty }
    }
}

/// The operator of a range.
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

impl Order {
    /// Its test.
    pub const fn op(self) -> Op {
        match self {
            Self::Lt => Op::Lt,
            Self::Le => Op::Le,
            Self::Gt => Op::Gt,
            Self::Ge => Op::Ge,
        }
    }

    /// How a query writes it.
    pub const fn sign(self) -> &'static str {
        match self {
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }
}

/// A box of a call that nothing but its arguments decides.
#[verus_spec(r =>
    ensures
        plainly(r.formal()),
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

/// Whether a value is what a literal stands for beside it.
pub fn equal(of: &Val, literal: &Literal, readings: Vec<Reading>) -> Predicate {
    let mut values = Vec::new();
    let mut tests = Vec::new();
    for reading in readings {
        match reading {
            Reading::Value(value) => values.push(value),
            Reading::Version | Reading::Beyond(_) => {}
            Reading::Network(network) => {
                tests.push(in_networks(&of.term, vec![network], of.ty == Ty::Ip));
            }
            Reading::Span(from, to) => {
                let at = |t| Term::constant(Constant::Time(t));
                let each = Predicate::all(vec![
                    test(Term::element("t"), Op::Ge, vec![at(from)]),
                    test(Term::element("t"), Op::Lt, vec![at(to)]),
                ]);
                let some = Predicate::some(of.term.again(), "t", each);
                tests.push(Predicate::settle(some));
            }
            Reading::Moment(_) | Reading::Unread => {
                tests.push(boxed_at_times("==", of, literal));
            }
        }
    }
    if !values.is_empty() {
        tests.insert(0, test(of.term.again(), Op::Eq(None), values));
    }
    any_of(tests)
}

/// Whether a value is before or after a literal.
///
/// `why` says why the order is open where the literal may be a version.
pub fn ordered(
    of: &Val,
    order: Order,
    literal: &Literal,
    readings: Vec<Reading>,
    why: &Unknown,
) -> Predicate {
    let boxed = || {
        let args = vec![of.term.again(), literal.term()];
        Predicate::settle(Predicate::truth(pure(order.sign(), args)))
    };
    let mut tests = Vec::new();
    let mut version = false;
    for reading in readings {
        match reading {
            Reading::Beyond(after) => {
                if after == matches!(order, Order::Lt | Order::Le) {
                    let any = Predicate::literal(Truth::True);
                    tests.push(only_of(of, "time", any));
                }
            }
            Reading::Unread if of.ty == Ty::Unknown => {
                tests.push(boxed_at_times(order.sign(), of, literal));
            }
            Reading::Value(value) => {
                tests.push(test(of.term.again(), order.op(), vec![value]));
            }
            // After a day is after its last moment, and before it before its
            // first.
            Reading::Span(from, to) => {
                let (op, at) = match order {
                    Order::Lt => (Op::Lt, from),
                    Order::Le => (Op::Lt, to),
                    Order::Gt => (Op::Ge, to),
                    Order::Ge => (Op::Ge, from),
                };
                let at = Term::constant(Constant::Time(at));
                tests.push(test(of.term.again(), op, vec![at]));
            }
            Reading::Moment(at) => {
                tests.push(test(of.term.again(), order.op(), vec![at]));
            }
            Reading::Network(_) if of.ty == Ty::Unknown => {
                let args = vec![Term::element("t"), literal.term()];
                let one = Predicate::truth(pure(order.sign(), args));
                tests.push(only_of(of, "ip", one));
            }
            Reading::Version => version = true,
            Reading::Network(_) | Reading::Unread => tests.push(boxed()),
        }
    }
    let plain = any_of(tests);
    match (version, of.ty) {
        (false, _) => plain,
        (true, Ty::Version) => boxed(),
        (true, _) => Predicate::open(why, plain, boxed()),
    }
}

/// A test of those values of a field that have a type.
pub fn only_of(of: &Val, word: &str, then: Predicate) -> Predicate {
    let kind = Term::call("type_of", vec![Term::element("t")]);
    let is = test(kind, Op::Eq(None), vec![Term::text(word)]);
    let each = Predicate::all(vec![is, then]);
    Predicate::settle(Predicate::some(of.term.again(), "t", each))
}

/// A box of a comparison with a text that is some time, for the values that are
/// times where the type of the field is not known.
pub fn boxed_at_times(operator: &str, of: &Val, literal: &Literal) -> Predicate {
    let made = |of: Term| Predicate::truth(pure(operator, vec![of, literal.term()]));
    if of.ty == Ty::Unknown {
        only_of(of, "time", made(Term::element("t")))
    } else {
        Predicate::settle(made(of.term.again()))
    }
}

/// Whether an address is in one of some networks. An IPv4 address is the IPv6
/// one it maps to. `sure` says that the value is an address and no text.
pub fn in_networks(of: &Term, networks: Vec<String>, sure: bool) -> Predicate {
    // `::ffff:10.0.0.1` is `10.0.0.1`.
    let networks = networks.into_iter();
    let mut networks: Vec<_> = networks.map(|n| address(&n).unwrap_or(n)).collect();
    if networks.iter().any(|n| has_every_ipv4(n)) {
        networks.push("0.0.0.0/0".to_owned());
    }
    let networks: Vec<_> = networks.iter().map(|n| Term::text(n)).collect();
    if sure {
        return test(of.again(), Op::Cidr, networks);
    }
    let kind = Term::call("type_of", vec![Term::element("t")]);
    let each = Predicate::all(vec![
        test(kind, Op::Eq(None), vec![Term::text("ip")]),
        test(Term::element("t"), Op::Cidr, networks),
    ]);
    Predicate::settle(Predicate::some(of.again(), "t", each))
}
