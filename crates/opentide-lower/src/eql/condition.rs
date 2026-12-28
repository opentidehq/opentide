//! EQL's conditions and the values they compare.
//!
//! Elasticsearch answers a condition in one of two ways. Where it compares a
//! field with a literal it asks the index, and a missing value is no match. Where
//! it computes something it runs a script on each value the fields have, one of
//! which has to match. Either way the answer is true or false, and `not` turns it
//! around.
//!
//! An optional field (`?user.id`) that no index has is `null` when the query is
//! planned, and most comparisons of it leave neither true nor false: [`Cond`].
//!
//! Verus: pending #5241

mod asked;
mod script;

#[cfg(verus_keep_ghost)]
use crate::eql::meaning::steps::{fields_after, fields_in as fields_in_parts, fields_of};
#[cfg(verus_keep_ghost)]
use crate::eql::meaning::{self, Asked, column_of, is_float, kind, read_as, selects, source_at};
use crate::eql::parts::{directly_in, is_same};
use crate::eql::value::{Literal, java_double, wild};
#[cfg(verus_keep_ghost)]
use crate::eql::written::{lemma_part_is_smaller, parts_in};
use crate::esql::value::{Ty, number, stored};
use crate::form::{Constant, Op, Predicate, Term, Unknown};
use crate::index::{any_of, negated, pure_of_event, test};
use crate::session::Session;
use crate::words::{Case, Truth};
use opentide_core::ByteSpan;
use opentide_eql::reading::{Calc, Expr, How, Says, Sign};
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::formed::admits;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Record;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::Text;
use std::cmp::Ordering;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{plainly, says, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_plain_gives, tells, worth};

/// What a condition is without an event to read.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Settled {
    /// It reads a field.
    No,
    /// It is this for every event.
    Is(bool),
    /// It reads none, or one that may have no mapping, and this lowering does not
    /// say what it is.
    Unsure,
}

/// Whether a condition is the same for every event.
// unproved(pending #5241)
pub fn settled(node: &Expr) -> Settled {
    match &node.says {
        Says::Bool(is) => Settled::Is(*is),
        Says::Not(of) => match settled(of) {
            Settled::Is(is) => Settled::Is(!is),
            other => other,
        },
        Says::And(parts) => joined(parts, false),
        Says::Or(parts) => joined(parts, true),
        _ if reads_a_sure_field(node) => Settled::No,
        Says::Compare(left, sign, right) => match (literal_of(left), literal_of(right)) {
            (Some(left), Some(right)) => match (numbers_in_order(&left, &right), sign) {
                (Some(order), _) => Settled::Is(holds_of(*sign, order)),
                (None, Sign::Eq | Sign::Ne) if left.is_like(&right) => {
                    Settled::Is((left == right) == (*sign == Sign::Eq))
                }
                _ => Settled::Unsure,
            },
            _ => Settled::Unsure,
        },
        _ => Settled::Unsure,
    }
}

/// The order Java puts two numbers in: whole ones exactly, and any others as
/// doubles, minus zero before zero. `None` where one is no number.
// unproved(pending #5241)
fn numbers_in_order(left: &Literal, right: &Literal) -> Option<Ordering> {
    Some(match (left, right) {
        (Literal::Int(a), Literal::Int(b)) => a.cmp(b),
        (Literal::Int(a), Literal::Real(b, _)) => real(*a).total_cmp(b),
        (Literal::Real(a, _), Literal::Int(b)) => a.total_cmp(&real(*b)),
        (Literal::Real(a, _), Literal::Real(b, _)) => a.total_cmp(b),
        _ => return None,
    })
}

/// A whole number as a double, as Java widens one.
// unproved(pending #5241)
#[expect(
    clippy::cast_precision_loss,
    reason = "Java rounds a long it widens in the same way"
)]
const fn real(n: i64) -> f64 {
    n as f64
}

/// The same of the parts of a connective, where a part that is `decides` decides
/// the whole.
// unproved(pending #5241)
fn joined(parts: &[Expr], decides: bool) -> Settled {
    let parts: Vec<_> = parts.iter().map(settled).collect();
    [Settled::Is(decides), Settled::Unsure, Settled::No]
        .into_iter()
        .find(|one| parts.contains(one))
        .unwrap_or(Settled::Is(!decides))
}

/// A condition, and whether it has an answer.
///
/// `null` in the query, or an optional field no index has, leaves a condition
/// with none before any event is read: `and` with one has none, `or` leaves it
/// out, `not` of one has none, and what has none selects nothing.
pub struct Cond {
    /// Whether it holds, where it has an answer. Never unknown.
    holds: Predicate,
    /// Whether it has one; it always does where this is `None`.
    has: Option<Predicate>,
    /// Whether what has no answer does not hold either.
    safe: bool,
}

impl Cond {
    const fn sure(holds: Predicate) -> Self {
        Self {
            holds,
            has: None,
            safe: true,
        }
    }

    /// One that never has an answer.
    fn none() -> Self {
        Self {
            holds: Predicate::literal(Truth::False),
            has: Some(Predicate::literal(Truth::False)),
            safe: true,
        }
    }

    /// Whether it selects an event.
    fn selects(self) -> Predicate {
        match self.has {
            Some(has) if !self.safe => Predicate::all(vec![self.holds, has]),
            _ => self.holds,
        }
    }
}

/// What a condition computes with, gathered while it is read.
#[verus_verify]
#[derive(Default)]
pub(super) struct Reads {
    /// What a script goes through: the column of each field, one for each time
    /// it names one (`n - n` takes two values of `n`), and what it has come to
    /// in a long run. `None` where the index is asked instead.
    pub(super) script: Option<Vec<Bound>>,
    /// The optional fields.
    pub(super) optional: Vec<String>,
    /// Whether it reads another field.
    pub(super) sure: bool,
    /// Whether which of the two zeros a number is matters.
    pub(super) signs: bool,
}

/// What a script gives a name of its own.
#[verus_verify]
pub(super) enum Bound {
    /// Each value of a column.
    Value(String),
    /// What a run has come to.
    SoFar(Term),
}

/// A side of a comparison: an expression, or the first steps of a run.
#[derive(Clone, Copy)]
pub(super) enum Left<'e> {
    One(&'e Expr),
    Run(&'e Expr, &'e [(Calc, Expr)]),
}

/// One query's conditions at work.
#[verus_verify]
pub(super) struct Lower<'q> {
    /// What the query writes of the part that is asked.
    pub(super) asking: ByteSpan,
    /// The draft.
    pub(super) s: Session<'q>,
    /// The query.
    pub(super) source: &'q str,
    /// Whether every index holds documents of ECS.
    pub(super) ecs: bool,
    pub(super) reads: Reads,
    /// Whether an `or` is in the condition, and what is compared in it more than once.
    pub(super) merged: Merged,
    /// The key of a step, and that of the step whose condition is asked of it too.
    pub(super) renamed: Option<(String, String)>,
}

/// Where Elasticsearch makes `==` of `in` and the other way round: of `x in (1.5)` in an
/// `or`, and of `x == 1.5 or x == 7`. What a script computes is rounded beside a list alone.
#[verus_verify]
#[derive(Default)]
pub(super) struct Merged {
    /// Whether it has an `or`, also one that it makes of the negation of an `and`.
    ored: bool,
    /// What a script computes and is looked for more than once.
    twice: Vec<Expr>,
}

impl Merged {
    // unproved(pending #5241)
    fn of(node: &Expr) -> Self {
        if !may_be_ored(node, false) {
            return Self::default();
        }
        let mut all = Vec::new();
        gather_looked_for(node, &mut all);
        let mut twice: Vec<Expr> = Vec::new();
        for (n, one) in all.iter().enumerate() {
            let again = all[..n].iter().any(|before| is_same(before, one));
            if again && !twice.iter().any(|known| is_same(known, one)) {
                twice.push((*one).clone());
            }
        }
        Self { ored: true, twice }
    }
}

/// Whether a condition has an `or`, or a negation of an `and`.
// unproved(pending #5241)
fn may_be_ored(node: &Expr, negated: bool) -> bool {
    let negated = match &node.says {
        Says::Or(_) => return true,
        Says::And(_) if negated => return true,
        // `(a and b) == false` is a negation too.
        Says::Not(_) | Says::Compare(..) => true,
        _ => negated,
    };
    node.parts()
        .into_iter()
        .any(|part| may_be_ored(part, negated))
}

/// An expression without a `+` before it, which Elasticsearch drops.
// unproved(pending #5241)
fn without_plus(node: &Expr) -> &Expr {
    match &node.says {
        Says::Signed { minus: false, of } => without_plus(of),
        _ => node,
    }
}

/// Adds what a script computes and compares with a number, or looks for in a list.
// unproved(pending #5241)
fn gather_looked_for<'e>(node: &'e Expr, all: &mut Vec<&'e Expr>) {
    let number = |e: &Expr| matches!(literal_of(e), Some(Literal::Real(..) | Literal::Int(_)));
    let computed = |e: &Expr| reads_a_field(e) && !is_field(e);
    match &node.says {
        Says::Compare(left, _, right) if computed(left) && number(right) => {
            all.push(without_plus(left));
        }
        Says::Compare(left, _, right) if computed(right) && number(left) => {
            all.push(without_plus(right));
        }
        Says::Among {
            of, how: How::In, ..
        } if computed(of) => all.push(without_plus(of)),
        _ => {
            for part in node.parts() {
                gather_looked_for(part, all);
            }
        }
    }
}

/// The name of the value of the `n`th field a script goes through.
pub(super) fn element(n: usize) -> String {
    format!("v{}", n + 1)
}

/// Whether a function is one of arithmetic.
// unproved(pending #5241)
pub(super) fn is_arithmetic(name: &str) -> bool {
    calculation(name).is_some()
}

/// The operator of a function of arithmetic.
// unproved(pending #5241)
fn calculation(name: &str) -> Option<Calc> {
    if name == "add" {
        Some(Calc::Add)
    } else if name == "subtract" {
        Some(Calc::Subtract)
    } else if name == "multiply" {
        Some(Calc::Multiply)
    } else if name == "divide" {
        Some(Calc::Divide)
    } else if name == "modulo" {
        Some(Calc::Modulo)
    } else {
        None
    }
}

/// Whether a literal is the number -0.0, which Java tells from 0.
// unproved(pending #5241)
fn is_minus_zero(literal: &Literal) -> bool {
    matches!(literal, Literal::Real(x, _) if *x == 0.0 && x.is_sign_negative())
}

/// The literal an expression is.
// unproved(pending #5241)
pub(super) fn literal_of(node: &Expr) -> Option<Literal> {
    match &node.says {
        Says::Null => Some(Literal::Null),
        Says::Bool(is) => Some(Literal::Bool(*is)),
        Says::Text(text) => Some(Literal::Text(text.clone())),
        Says::Number(raw) => written(raw),
        // A sign before a number is part of the literal.
        Says::Signed { minus, of } => {
            let Says::Number(raw) = &of.says else {
                return None;
            };
            let sign = if *minus { "-" } else { "" };
            written(&format!("{sign}{raw}"))
        }
        _ => None,
    }
}

/// The literals some expressions are, where each is one.
fn literals_of(nodes: &[Expr]) -> Option<Vec<Literal>> {
    nodes.iter().map(literal_of).collect()
}

/// The texts of some literals, where each is a text.
// unproved(pending #5241)
fn all_texts(literals: Vec<Literal>) -> Option<Vec<String>> {
    let texts = literals.into_iter().map(|l| match l {
        Literal::Text(text) => Some(text),
        _ => None,
    });
    texts.collect()
}

/// The texts of the literals that are not `null`, where each is a text.
// unproved(pending #5241)
fn texts_but_null(literals: &[Literal]) -> Option<Vec<String>> {
    let texts = literals.iter().filter(|l| **l != Literal::Null);
    let texts = texts.map(|l| match l {
        Literal::Text(text) => Some(text.clone()),
        _ => None,
    });
    texts.collect()
}

/// Whether an operator with a pattern is `==`: `like "a"`, and a `regex` that
/// one text alone matches.
// unproved(pending #5241)
pub(super) fn is_one_text(how: How, values: &[Expr]) -> bool {
    let texts = literals_of(values).and_then(all_texts).unwrap_or_default();
    if how == How::Like {
        !texts.is_empty() && texts.iter().all(|t| !wild(t) && !t.is_empty())
    } else if let (How::Regex, [only]) = (how, texts.as_slice()) {
        opentide_lucene::regexp::the_one_text(only).is_some()
    } else {
        false
    }
}

/// Whether an expression is a condition and not a value.
// unproved(pending #5241)
fn is_condition(node: &Expr) -> bool {
    match &node.says {
        Says::And(_) | Says::Or(_) | Says::Not(_) | Says::Compare(..) | Says::Among { .. } => true,
        Says::Call { name, .. } => {
            name == "startsWith"
                || name == "endsWith"
                || name == "stringContains"
                || name == "cidrMatch"
        }
        _ => false,
    }
}

/// What of a sum is null before any event is read.
pub(super) enum Nulls {
    None,
    /// The literal.
    Literal,
    /// An optional field beside another one, where no index has it.
    Field(String),
}

/// The `null` in a computation of numbers.
// unproved(pending #5241)
pub(super) fn nulls_in(node: &Expr) -> Nulls {
    if !has_math(node) {
        return Nulls::None;
    }
    if has_null(node) {
        return Nulls::Literal;
    }
    let fields = fields_in(node);
    match fields.iter().find(|(_, optional)| *optional) {
        Some((name, _)) if fields.len() > 1 => Nulls::Field(name.clone()),
        _ => Nulls::None,
    }
}

/// Whether a pattern is nothing but `*`.
fn any_text(pattern: &str) -> bool {
    !pattern.is_empty() && pattern.bytes().all(|b| b == b'*')
}

pub(super) fn written(raw: &str) -> Option<Literal> {
    Some(match number(raw)?.0 {
        Constant::Int(n) => Literal::Int(n),
        Constant::Real(x) => Literal::Real(x, java_double(x)),
        _ => return None,
    })
}

/// Whether an expression is a field, also one without a name.
// unproved(pending #5241)
pub(super) fn is_field(node: &Expr) -> bool {
    matches!(node.says, Says::Field { .. } | Says::Unnamed(_))
}

/// Whether an expression reads a field.
// unproved(pending #5241)
pub(super) fn reads_a_field(node: &Expr) -> bool {
    is_field(node) || node.parts().into_iter().any(reads_a_field)
}

/// Whether it reads one that is not optional.
// unproved(pending #5241)
fn reads_a_sure_field(node: &Expr) -> bool {
    matches!(
        node.says,
        Says::Field {
            optional: false,
            ..
        }
    ) || node.parts().into_iter().any(reads_a_sure_field)
}

/// Whether it is `null` before any event is read: the word, or arithmetic on it.
// unproved(pending #5241)
fn is_null(node: &Expr) -> bool {
    match &node.says {
        Says::Null => true,
        Says::Signed { of, .. } => is_null(of),
        Says::Math(first, rest) => is_null(first) || rest.iter().any(|(_, next)| is_null(next)),
        Says::Call { name, args, .. } => is_arithmetic(name) && args.iter().any(is_null),
        _ => false,
    }
}

/// Whether it is nothing but remainders, which the planner does not solve.
// unproved(pending #5241)
fn is_remainder(node: &Expr) -> bool {
    match &node.says {
        Says::Math(_, rest) => rest.iter().all(|(calc, _)| matches!(calc, Calc::Modulo)),
        Says::Call { name, .. } => name == "modulo",
        _ => false,
    }
}

/// Whether a side of a comparison reads no field.
// unproved(pending #5241)
pub(super) fn constant(left: Left<'_>) -> bool {
    match left {
        Left::One(node) => !reads_a_field(node),
        Left::Run(first, rest) => {
            !reads_a_field(first) && rest.iter().all(|(_, next)| !reads_a_field(next))
        }
    }
}

/// Whether it computes with numbers, in a run.
// unproved(pending #5241)
fn has_math(node: &Expr) -> bool {
    matches!(node.says, Says::Math(..)) || node.parts().into_iter().any(has_math)
}

/// Whether it writes `null`.
// unproved(pending #5241)
pub(super) fn has_null(node: &Expr) -> bool {
    matches!(node.says, Says::Null) || node.parts().into_iter().any(has_null)
}

/// The fields an expression reads, once each, and whether each is optional. Without lineage
/// in it, they are the fields it names (`fields_of`), the first of them first.
#[verus_spec(r =>
    ensures
        !holds_lineage(*node) ==> {
            &&& forall|x: Text| #[trigger]
                names_read(r@).contains(x) <==> fields_of(*node).contains(x)
            &&& fields_of(*node).len() > 0 ==> r@.len() > 0 && r@[0].0@ == fields_of(*node)[0]
        },
)]
pub fn fields_in(node: &Expr) -> Vec<(String, bool)> {
    let mut all = Vec::new();
    proof! { assert(names_read(all@) =~= Seq::<Text>::empty()); }
    gather_fields(node, &mut all);
    all
}

/// Adds the fields an expression reads that are not there yet.
#[verus_spec(
    ensures
        old(all)@.len() <= final(all)@.len(),
        forall|i: int| 0 <= i < old(all)@.len() ==> #[trigger] final(all)@[i] == old(all)@[i],
        !holds_lineage(*node) ==> {
            &&& forall|x: Text| #[trigger]
                names_read(final(all)@).contains(x) <==> names_read(old(all)@).contains(x)
                    || fields_of(*node).contains(x)
            &&& old(all)@.len() == 0 && fields_of(*node).len() > 0 ==> final(all)@.len() > 0
                && final(all)@[0].0@ == fields_of(*node)[0]
            &&& fields_of(*node).len() == 0 ==> final(all)@.len() == old(all)@.len()
        },
    decreases *node,
)]
fn gather_fields(node: &Expr, all: &mut Vec<(String, bool)>) {
    if let Says::Field { name, optional } = &node.says {
        proof_decl! { let ghost before = names_read(all@); }
        if !has_field(all, name) {
            all.push((name.clone(), *optional));
            proof! { assert(names_read(all@) =~= before.push(name@)); }
        }
        proof! {
            assert(fields_of(*node) =~= seq![name@]);
            assert forall|x: Text| #[trigger]
                names_read(all@).contains(x) <==> before.contains(x) || fields_of(*node).contains(x) by {
                lemma_contains_add(before, seq![name@], x);
                assert(before.push(name@) =~= before + seq![name@]);
                assert(seq![name@].contains(x) <==> x == name@) by {
                    assert(seq![name@][0] == name@);
                }
            }
        }
        return;
    }
    let parts = directly_in(node);
    let mut n = 0;
    proof_decl! {
        let ghost was = names_read(all@);
        let ghost known = !holds_lineage(*node);
    }
    proof! {
        if known {
            lemma_fields_along_parts(*node);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= parts.len(),
            parts@.len() == parts_in(*node).len(),
            forall|i: int| 0 <= i < parts@.len() ==> *#[trigger] parts@[i] == parts_in(*node)[i],
            !(node.says is Field),
            known == !holds_lineage(*node),
            old(all)@.len() <= all@.len(),
            forall|i: int| 0 <= i < old(all)@.len() ==> #[trigger] all@[i] == old(all)@[i],
            was == names_read(old(all)@),
            known ==> {
                &&& forall|x: Text| #[trigger]
                    names_read(all@).contains(x) <==> was.contains(x) || fields_along(
                        parts_in(*node),
                        n as nat,
                    ).contains(x)
                &&& old(all)@.len() == 0 && fields_along(parts_in(*node), n as nat).len() > 0
                    ==> all@.len() > 0 && all@[0].0@ == fields_along(parts_in(*node), n as nat)[0]
                &&& fields_along(parts_in(*node), n as nat).len() == 0 ==> all@.len() == old(
                    all,
                )@.len()
            },
        decreases parts.len() - n,
    ))]
    while n < parts.len() {
        proof_decl! { let ghost so_far = names_read(all@); }
        proof! { lemma_part_is_smaller(*node, n as int); }
        gather_fields(parts[n], all);
        proof! {
            if known {
                let part = parts_in(*node)[n as int];
                let read = fields_along(parts_in(*node), n as nat);
                assert(!holds_lineage(part));
                assert(fields_along(parts_in(*node), (n + 1) as nat) == read + fields_of(part));
                assert forall|x: Text| #[trigger]
                    names_read(all@).contains(x) <==> was.contains(x) || fields_along(
                        parts_in(*node),
                        (n + 1) as nat,
                    ).contains(x) by {
                    lemma_contains_add(read, fields_of(part), x);
                    assert(so_far.contains(x) <==> was.contains(x) || read.contains(x));
                }
                if read.len() == 0 {
                    assert(read + fields_of(part) =~= fields_of(part));
                }
            }
        }
        n += 1;
    }
    proof! {
        if known {
            lemma_fields_along_parts(*node);
        }
    }
}

/// Whether a field of this name is among those gathered.
#[verus_spec(r =>
    ensures
        r == names_read(all@).contains(name@),
)]
fn has_field(all: &[(String, bool)], name: &String) -> bool {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= all.len(),
            forall|i: int| 0 <= i < n ==> #[trigger] names_read(all@)[i] != name@,
        decreases all.len() - n,
    ))]
    while n < all.len() {
        if all[n].0 == *name {
            proof! { assert(names_read(all@)[n as int] == name@); }
            return true;
        }
        n += 1;
    }
    false
}

verus! {

/// The names of the fields gathered.
pub open spec fn names_read(all: Seq<(String, bool)>) -> Seq<Text> {
    all.map_values(|field: (String, bool)| field.0@)
}

/// Whether there is lineage (`child of [...]`) in an expression.
pub open spec fn holds_lineage(e: Expr) -> bool
    decreases e,
{
    e.says is Lineage || exists|i: int|
        0 <= i < parts_in(e).len() && decreases_to!(e => parts_in(e)[i]) && holds_lineage(
            #[trigger] parts_in(e)[i],
        )
}

/// The fields of the first `n` of some expressions.
spec fn fields_along(parts: Seq<Expr>, n: nat) -> Seq<Text>
    decreases n,
{
    if n == 0 || n > parts.len() {
        Seq::empty()
    } else {
        fields_along(parts, (n - 1) as nat) + fields_of(parts[n - 1])
    }
}

/// What holds lineage in none of its parts and is none names the fields of its parts.
proof fn lemma_fields_along_parts(e: Expr)
    requires
        !holds_lineage(e),
        !(e.says is Field),
    ensures
        fields_of(e) == fields_along(parts_in(e), parts_in(e).len()),
        forall|i: int| 0 <= i < parts_in(e).len() ==> !holds_lineage(#[trigger] parts_in(e)[i]),
{
    assert forall|i: int| 0 <= i < parts_in(e).len() implies !holds_lineage(
        #[trigger] parts_in(e)[i],
    ) by {
        lemma_part_is_smaller(e, i);
    }
    let parts = parts_in(e);
    match e.says {
        Says::And(of) => {
            lemma_fields_in_along(of, parts, 0, of@.len());
        },
        Says::Or(of) => {
            lemma_fields_in_along(of, parts, 0, of@.len());
        },
        Says::Call { args, .. } => {
            lemma_fields_in_along(args, parts, 0, args@.len());
        },
        Says::Not(of) => {
            assert(fields_along(parts, 0) =~= Seq::empty());
            assert(fields_along(parts, 1) =~= fields_of(*of));
        },
        Says::Signed { of, .. } => {
            assert(fields_along(parts, 0) =~= Seq::empty());
            assert(fields_along(parts, 1) =~= fields_of(*of));
        },
        Says::Compare(left, _, right) => {
            assert(fields_along(parts, 0) =~= Seq::empty());
            assert(fields_along(parts, 1) =~= fields_of(*left));
            assert(fields_along(parts, 2) =~= fields_of(*left) + fields_of(*right));
        },
        Says::Among { of, values, .. } => {
            assert(fields_along(parts, 0) =~= Seq::empty());
            assert(fields_along(parts, 1) =~= fields_of(*of));
            lemma_fields_in_along(values, parts, 1, values@.len());
        },
        Says::Math(first, rest) => {
            assert(fields_along(parts, 0) =~= Seq::empty());
            assert(fields_along(parts, 1) =~= fields_of(*first));
            lemma_fields_after_along(rest, parts, rest@.len());
        },
        _ => {
            assert(fields_of(e) =~= Seq::empty());
        },
    }
}

/// The fields of some parts that stand after the first `before` of others.
proof fn lemma_fields_in_along(of: Vec<Expr>, parts: Seq<Expr>, before: nat, n: nat)
    requires
        n <= of@.len(),
        before + of@.len() == parts.len(),
        forall|i: int| 0 <= i < of@.len() ==> parts[before + i] == #[trigger] of@[i],
    ensures
        fields_along(parts, before + n) == fields_along(parts, before) + fields_in_parts(of, n),
    decreases n,
{
    if n == 0 {
        assert(fields_along(parts, before) + fields_in_parts(of, n) =~= fields_along(
            parts,
            before,
        ));
    } else {
        lemma_fields_in_along(of, parts, before, (n - 1) as nat);
        assert(parts[before + (n - 1)] == of@[n - 1]);
        assert(fields_along(parts, before + n) =~= fields_along(parts, before) + fields_in_parts(
            of,
            n,
        ));
    }
}

/// The fields of the operands after the first of some arithmetic.
proof fn lemma_fields_after_along(rest: Vec<(Calc, Expr)>, parts: Seq<Expr>, n: nat)
    requires
        n <= rest@.len(),
        rest@.len() + 1 == parts.len(),
        forall|i: int| 0 <= i < rest@.len() ==> parts[i + 1] == (#[trigger] rest@[i]).1,
    ensures
        fields_along(parts, n + 1) == fields_along(parts, 1) + fields_after(rest, n),
    decreases n,
{
    if n == 0 {
        assert(fields_along(parts, 1) + fields_after(rest, n) =~= fields_along(parts, 1));
    } else {
        lemma_fields_after_along(rest, parts, (n - 1) as nat);
        assert(parts[(n - 1) + 1] == rest@[n - 1].1);
        assert(fields_along(parts, n + 1) =~= fields_along(parts, 1) + fields_after(rest, n));
    }
}

/// What two sequences hold, one after the other, one of them holds.
proof fn lemma_contains_add(one: Seq<Text>, other: Seq<Text>, x: Text)
    ensures
        (one + other).contains(x) <==> one.contains(x) || other.contains(x),
{
    if one.contains(x) {
        let i = choose|i: int| 0 <= i < one.len() && one[i] == x;
        assert((one + other)[i] == x);
    }
    if other.contains(x) {
        let i = choose|i: int| 0 <= i < other.len() && other[i] == x;
        assert((one + other)[one.len() + i] == x);
    }
}

} // verus!

/// The sign that says the same with the sides turned around.
// unproved(pending #5241)
pub(super) const fn mirrored(sign: Sign) -> Sign {
    match sign {
        Sign::Lt => Sign::Gt,
        Sign::Le => Sign::Ge,
        Sign::Gt => Sign::Lt,
        Sign::Ge => Sign::Le,
        same => same,
    }
}

/// Whether a comparison holds of two values in an order.
// unproved(pending #5241)
const fn holds_of(sign: Sign, order: Ordering) -> bool {
    match sign {
        Sign::Eq => order.is_eq(),
        Sign::Ne => order.is_ne(),
        Sign::Lt => order.is_lt(),
        Sign::Le => order.is_le(),
        Sign::Gt => order.is_gt(),
        Sign::Ge => order.is_ge(),
    }
}

// unproved(pending #5241)
const fn truth(is: bool) -> Truth {
    if is { Truth::True } else { Truth::False }
}

/// An operator as the query writes it, for a box.
// unproved(pending #5241)
const fn sign_text(sign: Sign) -> &'static str {
    match sign {
        Sign::Eq => "==",
        Sign::Ne => "!=",
        Sign::Lt => "<",
        Sign::Le => "<=",
        Sign::Gt => ">",
        Sign::Ge => ">=",
    }
}

verus! {

/// The keys that stand in another's place, as the meaning has them.
pub(super) open(super) spec fn renamed(of: Option<(String, String)>) -> Seq<
    (Seq<char>, Seq<char>),
> {
    match of {
        Some((from, to)) => seq![(from@, to@)],
        None => Seq::empty(),
    }
}

/// What a condition is asked of where a module reads this row.
pub(super) open(super) spec fn asked_of(
    w: World,
    ecs: bool,
    query: Seq<char>,
    renamed: Seq<(Seq<char>, Seq<char>)>,
    row: Record,
) -> Asked {
    Asked { env: w.env, own: w.module.tokenizers, now: w.run.now, ecs, query, renamed, row }
}

impl Lower<'_> {
    /// Whether every index holds documents of ECS.
    pub(super) open(super) spec fn of_ecs(self) -> bool {
        self.ecs
    }

    /// Whether a condition is asked of what the module reads in a place of it.
    pub(super) open(super) spec fn fits(self, q: Asked, w: World, at: Scope) -> bool {
        &&& admits(w.module, w.env)
        &&& q == asked_of(w, self.of_ecs(), self.source@, renamed(self.renamed), at.row)
    }

    /// Whether it lowers the same query as another, in the same way.
    pub(super) open(super) spec fn goes_on(self, of: Self) -> bool {
        &&& self.of_ecs() == of.of_ecs()
        &&& self.source == of.source
        &&& self.renamed == of.renamed
        &&& self.s.named() == of.s.named()
        &&& self.s.alone() == of.s.alone()
        &&& self.s.cuts() == of.s.cuts()
        &&& self.s.call() == of.s.call()
    }
}

} // verus!
#[verus_verify]
impl<'q> Lower<'q> {
    /// One for a query.
    #[verus_spec(r =>
        ensures
            r.of_ecs() == ecs,
            r.source == source,
            r.renamed is None,
            r.s == s,
    )]
    pub(super) fn new(s: Session<'q>, source: &'q str, ecs: bool) -> Self {
        Self {
            asking: ByteSpan { start: 0, end: 0 },
            s,
            source,
            ecs,
            reads: Reads::default(),
            merged: Merged::default(),
            renamed: None,
        }
    }

    /// The text of an expression.
    // unproved(library): it cuts the text at bytes, which the parser gave
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r@ == source_at(self.source@, node.at))]
    pub(super) fn text(&self, node: &Expr) -> &'q str {
        let at = node.at;
        self.source.get(at.start..at.end).unwrap_or_default()
    }
}

impl Lower<'_> {
    /// Why a value is open, for one field where the answer goes by it.
    pub(super) fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile.unknown(name);
        if let Some(field) = field {
            of.id = format!("{}:{field}", of.id);
        }
        of
    }
}

#[verus_verify]
impl Lower<'_> {
    /// A field as a column of the event.
    #[verus_spec(r =>
        ensures
            plainly(r.formal()),
            forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), worth(w, r, at, meaning::value_of(q, name@))]
                self.fits(q, w, at) ==> worth(w, r, at, meaning::value_of(q, name@)),
    )]
    pub(super) fn column(&self, name: &str) -> Term {
        let r = Term::field(&self.stored(name), None);
        proof! {
            assert forall|q: Asked, w: World, at: Scope|
                #![trigger self.fits(q, w, at), worth(w, r, at, meaning::value_of(q, name@))]
                self.fits(q, w, at) implies worth(w, r, at, meaning::value_of(q, name@)) by {
                assert forall|x: means::Term| #[trigger] says_term(r.formal(), x) implies gives(w, x, at, meaning::value_of(q, name@)) by {
                    lemma_plain_gives(w, x, at, meaning::value_of(q, name@));
                }
            }
        }
        r
    }

    /// The name a field is read by: a key of this step's, in the place of another's.
    #[verus_spec(r => ensures r@ == read_as(renamed(self.renamed), name@))]
    fn stands_for<'n>(&'n self, name: &'n str) -> &'n str {
        proof! { reveal_with_fuel(read_as, 2); }
        match &self.renamed {
            Some((from, to)) if from.as_str() == name => to.as_str(),
            _ => name,
        }
    }

    #[verus_spec(r =>
        ensures
            r@ == column_of(read_as(renamed(self.renamed), name@)),
    )]
    pub(super) fn stored(&self, name: &str) -> String {
        let name = self.stands_for(name);
        if name == "@timestamp" {
            "$time".to_owned()
        } else {
            stored(name)
        }
    }

    /// Whether the index holds a field as a `float`.
    // unproved(vendor): what ECS maps a name to is Elastic's data
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == is_float(name@, self.of_ecs()))]
    pub(super) fn is_float(&self, name: &str) -> bool {
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.is_some_and(|field| field.type_name == "float")
    }

    // unproved(vendor): what ECS maps a name to is Elastic's data
    #[verus_verify(external_body)]
    #[verus_spec(r => ensures r == kind(name@, self.of_ecs()))]
    pub(super) fn ty(&self, name: &str) -> Ty {
        if name == "@timestamp" {
            return Ty::Time;
        }
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.map_or(Ty::Unknown, |field| Ty::mapped(&field.type_name))
    }
}

impl Lower<'_> {
    /// Begins a condition the index is asked, or one a script computes from each
    /// combination of the values its fields have.
    pub(super) fn start(&mut self, script: bool) {
        self.reads = Reads {
            script: script.then(Vec::new),
            ..Reads::default()
        };
    }

    /// Ends it, as what `holds` of what it read. `nothing` says that it has no
    /// answer where every field it reads is optional and without a mapping.
    // unproved(pending #5241)
    pub(super) fn answered(&mut self, mut holds: Predicate, nothing: bool) -> Cond {
        let reads = std::mem::take(&mut self.reads);
        for (n, bound) in reads.script.unwrap_or_default().iter().enumerate().rev() {
            let of = match bound {
                Bound::Value(column) => Term::field(column, None),
                Bound::SoFar(term) => Term::call("list", vec![term.again()]),
            };
            holds = Predicate::some(of, &element(n), holds);
            if n == 0 {
                holds = Predicate::settle(holds);
            }
        }
        let has = (nothing && !reads.sure && !reads.optional.is_empty())
            .then(|| self.mapped(&reads.optional));
        Cond {
            holds,
            has,
            safe: true,
        }
    }

    /// Whether an index has one of these fields. One an event has is in an index.
    // unproved(pending #5241)
    pub(super) fn mapped(&self, fields: &[String]) -> Predicate {
        let mut each = Vec::new();
        for name in fields {
            each.push(Predicate::present(self.column(name)));
            each.push(self.by_mapping(
                name,
                Predicate::literal(Truth::True),
                Predicate::literal(Truth::False),
            ));
        }
        Predicate::some_of(each)
    }

    /// One predicate where an index has a field, and another where none has.
    fn by_mapping(&self, name: &str, mapped: Predicate, not: Predicate) -> Predicate {
        Predicate::open(
            &self.unknown("unmapped", Some(self.stands_for(name))),
            mapped,
            not,
        )
    }

    /// What `!=` and `not in` give: the answer turned around.
    // unproved(pending #5241)
    pub(super) fn turned(of: Cond, negate: bool) -> Cond {
        if !negate {
            return of;
        }
        Cond {
            holds: negated(of.holds),
            safe: of.has.is_none(),
            has: of.has,
        }
    }

    /// The letter case of a text beside an operator that ignores it. The index
    /// folds ASCII only, a script every letter; a pattern folds ASCII in both.
    // unproved(pending #5241)
    pub(super) fn folds(&self) -> Case {
        if self.reads.script.is_some() {
            Case::Simple
        } else {
            Case::Ascii
        }
    }
}

#[verus_verify]
impl Lower<'_> {
    /// The condition of a `where`, as what it selects.
    // unproved(pending #5241)
    #[verus_verify(external_body)]
    #[verus_spec(r =>
        ensures
            final(self).goes_on(*old(self)),
            forall|q: Asked, w: World, at: Scope, p: means::Predicate|
                #![trigger old(self).fits(q, w, at), says(r.formal(), p)]
                old(self).fits(q, w, at) && says(r.formal(), p) ==> tells(w, p, at, selects(q, *node)),
    )]
    pub(super) fn filter(&mut self, node: &Expr) -> Predicate {
        self.merged = Merged::of(node);
        self.condition(node).selects()
    }
}

impl Lower<'_> {
    pub(super) fn placed(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.s.place(at), self.s.via())
    }

    // unproved(pending #5241)
    pub(super) fn condition(&mut self, node: &Expr) -> Cond {
        let cond = match &node.says {
            Says::And(parts) => self.all(parts),
            Says::Or(parts) => self.either(parts),
            Says::Not(of) => {
                let of = self.condition(of);
                let safe = of.has.is_none();
                Cond {
                    holds: negated(of.holds),
                    has: of.has,
                    safe,
                }
            }
            _ => self.leaf(node),
        };
        Cond {
            holds: self.placed(cond.holds, node.at),
            ..cond
        }
    }

    /// The parts of an `and`.
    // unproved(pending #5241)
    pub(super) fn all(&mut self, parts: &[Expr]) -> Cond {
        let mut holds = Vec::new();
        let mut has = Vec::new();
        let mut safe = true;
        for part in parts {
            let part = self.condition(part);
            safe = safe && part.safe;
            holds.push(part.holds);
            has.extend(part.has);
        }
        // Elasticsearch asks nothing where one is false for every event.
        if parts.iter().any(|part| settled(part) == Settled::Is(false)) {
            return Cond::sure(Predicate::all(holds));
        }
        Cond {
            holds: Predicate::all(holds),
            has: (!has.is_empty()).then(|| Predicate::all(has)),
            safe,
        }
    }

    /// The parts of an `or`.
    // unproved(pending #5241)
    fn either(&mut self, parts: &[Expr]) -> Cond {
        let mut conds = Vec::new();
        for part in parts {
            conds.push(self.condition(part));
        }
        // Elasticsearch leaves out what is false for every event.
        let left = |part: &Expr| settled(part) != Settled::Is(false);
        let some = parts.iter().any(left);
        let asked = conds
            .iter()
            .zip(parts)
            .filter(|(_, part)| !some || left(part));
        let has: Option<Vec<_>> = asked
            .map(|(cond, _)| cond)
            .map(|p| p.has.as_ref().map(Predicate::again))
            .collect();
        let each = conds.into_iter().zip(parts);
        let each = each.map(|(cond, part)| self.placed(cond.selects(), part.at));
        Cond {
            holds: Predicate::some_of(each.collect()),
            has: has.map(any_of),
            safe: true,
        }
    }

    /// A condition without connectives.
    // unproved(pending #5241)
    fn leaf(&mut self, node: &Expr) -> Cond {
        self.asking = node.at;
        match &node.says {
            Says::Compare(left, sign, right) => self.comparison(left, *sign, right),
            Says::Among {
                of,
                negated,
                how,
                values,
            } => self.predicate(of, *negated, *how, values),
            Says::Call { name, folded, args } => self.called(name, *folded, args),
            Says::Bool(is) => Cond::sure(Predicate::literal(truth(*is))),
            Says::Null => Cond::none(),
            Says::Field { .. } | Says::Unnamed(_) => {
                self.start(false);
                let of = self.value(node).term;
                let holds = test(of, Op::Eq(None), vec![Literal::Bool(true).term()]);
                self.answered(holds, true)
            }
            _ => Cond::sure(self.unread(node)),
        }
    }

    /// A condition that is not read, as a box where it is written: what is in
    /// it is in the box.
    // unproved(pending #5241)
    fn unread(&self, node: &Expr) -> Predicate {
        let of = self.unread_value(node);
        let of = of.at(self.s.place(node.at), self.s.via());
        Predicate::settle(Predicate::truth(of))
    }

    /// What only Elasticsearch says of an event: a box of that name, given the event, its
    /// time, which is no column of it by its name, what the query writes, and each key that
    /// stands in another's place. The same of these is the same answer.
    // unproved(pending #5241)
    pub(super) fn asked_of_event(&self, name: &str, written: Option<&str>) -> Term {
        let mut args = vec![Term::field("$time", None)];
        args.extend(written.map(Term::text));
        args.extend(self.renaming());
        pure_of_event(name, args)
    }

    /// A part that is not read. Its text names fields, so its answer is another
    /// for each event.
    // unproved(pending #5241)
    pub(super) fn unread_value(&self, node: &Expr) -> Term {
        self.asked_of_event(self.text(node), None)
    }

    // Comparisons ------------------------------------------------------------

    // unproved(pending #5241)
    fn comparison(&mut self, left: &Expr, sign: Sign, right: &Expr) -> Cond {
        // `5 < n` is `n > 5`.
        let (left, right, sign) = if reads_a_field(right) && !reads_a_field(left) {
            (right, left, mirrored(sign))
        } else {
            (left, right, sign)
        };
        if reads_a_field(right) {
            // Elasticsearch refuses a comparison of two fields.
            return self.not_followed(left, right, sign);
        }
        // A function of `null` may give `null` or a value: a box says which.
        let null = is_null(right);
        if !null && has_null(right) {
            return self.not_followed(left, right, sign);
        }
        let literal = if null {
            Some(Literal::Null)
        } else {
            literal_of(right)
        };
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && let Some(order) = numbers_in_order(&a, b)
        {
            return Cond::sure(Predicate::literal(truth(holds_of(sign, order))));
        }
        // A text and a number are in no order, and are not unequal either.
        if let (Some(a), Some(b)) = (literal_of(left), &literal)
            && !a.is_like(b)
            && !matches!((&a, b), (Literal::Null, _) | (_, Literal::Null))
        {
            self.unasked(left);
            self.unasked(right);
            return Cond::none();
        }
        if let (Sign::Eq | Sign::Ne, Some(literal)) = (sign, &literal)
            && is_condition(left)
        {
            return self.against_truth(left, literal, sign == Sign::Ne);
        }
        if literal == Some(Literal::Null) {
            return self.with_null(left, sign, right);
        }
        // Of a sum with `null` in it, the planner solves for the field, so it
        // is not before or after anything only where it reads none.
        if is_null(left)
            && (!reads_a_field(left) || is_remainder(left))
            && !matches!(sign, Sign::Eq | Sign::Ne)
        {
            self.unasked(right);
            return Cond::none();
        }
        let nulls = nulls_in(left);
        if !matches!(nulls, Nulls::None) {
            return self.around_null(&nulls, left, right, sign);
        }
        // Another `==` may make a list of it.
        if matches!(sign, Sign::Eq | Sign::Ne)
            && (self.merged.twice.iter()).any(|one| is_same(one, without_plus(left)))
            && self.is_another_in_a_list(left, right)
        {
            return self.not_followed(left, right, sign);
        }
        self.compared(left, right, sign, literal)
    }

    /// A comparison that a box says.
    // unproved(pending #5241)
    pub(super) fn not_followed(&mut self, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        self.start(false);
        // What they read decides whether the condition is sure.
        self.value(left);
        self.value(right);
        let holds = self.boxed_part(sign_text(sign));
        self.answered(holds, false)
    }

    /// A sum with `null` in it, or with an optional field beside another. The
    /// planner solves it for the other field, and what comes of that is not
    /// followed.
    // unproved(pending #5241)
    fn around_null(&mut self, nulls: &Nulls, left: &Expr, right: &Expr, sign: Sign) -> Cond {
        let boxed = self.not_followed(left, right, sign);
        let Nulls::Field(name) = nulls else {
            return boxed;
        };
        let literal = literal_of(right);
        let of = self.compared(left, right, sign, literal);
        let there = Predicate::all(vec![
            Predicate::present(self.column(name)),
            of.holds.again(),
        ]);
        let holds = self.by_mapping(name, of.holds, boxed.holds);
        // An event that has the field is in an index.
        Cond::sure(any_of(vec![there, holds]))
    }

    /// A part that no event is asked about, whatever it says.
    pub(super) fn unasked(&mut self, of: &Expr) {
        self.s
            .leave_out(of.at, "a comparison with `null` is neither true nor false");
    }

    // `in`, `:`, `like` and `regex` ------------------------------------------

    // unproved(pending #5241)
    fn predicate(&mut self, left: &Expr, negate: bool, how: How, values: &[Expr]) -> Cond {
        // Elasticsearch drops a `+` before a field.
        if let Says::Signed { minus: false, of } = &left.says
            && reads_a_field(of)
        {
            return self.predicate(of, negate, how, values);
        }
        let script = !is_field(left);
        let literals = literals_of(values);
        let texts = literals.as_deref().and_then(texts_but_null);
        if values.iter().any(|n| matches!(n.says, Says::Null)) {
            let only = values.iter().all(|n| matches!(n.says, Says::Null));
            // Elasticsearch takes `null` among the values of `in`, and among
            // those of `:` and `in~` beside a computed text. Else the query fails.
            let text = matches!(how, How::Is | How::InFold) && script && !is_condition(left);
            if how != How::In && !text {
                self.start(script);
                self.value(left);
                let holds = self.boxed_lookup(how, values);
                let of = self.answered(holds, false);
                return Self::turned(of, negate);
            }
            if only {
                self.s.leave_out(left.at, "nothing is equal to `null`");
                // `in` is neither true nor false of `null` alone, and `not in` too, and so
                // is each of what reads no field.
                return if how == How::In || !reads_a_field(left) {
                    Cond::none()
                } else if !reads_a_sure_field(left) {
                    self.start(true);
                    self.value(left);
                    let of = self.answered(Predicate::literal(Truth::False), true);
                    Self::turned(of, negate)
                } else {
                    Self::turned(Cond::sure(Predicate::literal(Truth::False)), negate)
                };
            }
        }
        let pattern = matches!(how, How::Is | How::Like | How::LikeFold);
        let regex = matches!(how, How::Regex | How::RegexFold);
        let every = texts.as_ref().is_some_and(|texts| {
            if regex {
                opentide_lucene::regexp::matches_everything(&texts.join("|")) == Some(true)
            } else {
                // The index is asked for each pattern of a list, and so is a constant
                // but by `like`.
                let joined = script && (reads_a_field(left) || how == How::Like);
                let any = joined || texts.len() == 1;
                pattern && any && texts.iter().any(|t| any_text(t))
            }
        });
        if every {
            // It has a value, whichever.
            self.start(script);
            let holds = Predicate::present(self.value(left).term);
            let has = self.answered(holds, false);
            return Self::turned(has, negate);
        }
        let equals = is_one_text(how, values);
        self.start(script);
        let holds = self.looked_up(left, how, values, literals, texts);
        let mut of = self.answered(holds, !equals);
        if !equals {
            let null = values.iter().any(|n| matches!(n.says, Says::Null));
            of = self.of_constants(of, &[left], null);
        }
        Self::turned(of, negate)
    }

    /// The same condition where what it asks reads no field: it has no answer
    /// where one of these is null, nor where it does not hold and is asked of a
    /// list with `null` in it.
    // unproved(pending #5241)
    pub(super) fn of_constants(&mut self, cond: Cond, of: &[&Expr], null: bool) -> Cond {
        if of.iter().any(|node| reads_a_field(node)) {
            return cond;
        }
        let mut has = Vec::new();
        for node in of {
            match literal_of(node) {
                Some(Literal::Null) => return Cond::none(),
                Some(_) => {}
                None => has.push(Predicate::settle(Predicate::present(self.value(node).term))),
            }
        }
        let holds = Predicate::settle(cond.holds);
        if null {
            has.push(holds.again());
        }
        Cond {
            holds,
            has: (!has.is_empty()).then(|| Predicate::all(has)),
            safe: true,
        }
    }

    // Functions --------------------------------------------------------------

    /// A function as a condition.
    // unproved(pending #5241)
    fn called(&mut self, name: &str, folded: bool, args: &[Expr]) -> Cond {
        let first_is_field = args.first().is_some_and(is_field);
        let literals = literals_of(args.get(1..).unwrap_or_default());
        let texts = literals.and_then(all_texts);
        let script = !(first_is_field && args.iter().skip(1).all(|n| !reads_a_field(n)));
        self.start(script);
        let holds = self.call_holds(name, folded, args, texts.as_deref());
        let of = self.answered(holds, true);
        self.of_constants(of, &args.iter().collect::<Vec<_>>(), false)
    }
}

#[cfg(test)]
mod tests {
    use super::{Expr, Lower, Ty};
    use crate::session::Session;
    use opentide_eql::reading::{Asks, Says};

    fn over(query: &str, ecs: bool) -> Lower<'_> {
        Lower::new(Session::new(crate::eql::profile(), query), query, ecs)
    }

    #[test]
    fn the_text_of_a_part_is_what_the_query_writes_there() {
        let query = "any where s == \"é\" and n > 5";
        let read = opentide_eql::reading::read(query).ok().flatten().unwrap();
        let Asks::Events(events) = read.asks else {
            panic!("an event query");
        };
        let of = over(query, false);
        let all: Expr = events.condition.unwrap();
        assert_eq!(of.text(&all), "s == \"é\" and n > 5");
        let Says::And(parts) = &all.says else {
            panic!("an `and`");
        };
        assert_eq!(of.text(&parts[0]), "s == \"é\"");
        assert_eq!(of.text(&parts[1]), "n > 5");
    }

    #[test]
    fn a_type_is_that_of_ecs_where_the_indices_hold_it() {
        let (known, not) = (over("", true), over("", false));
        assert_eq!(known.ty("process.pid"), Ty::mapped("long"));
        assert_eq!(known.ty("source.ip"), Ty::mapped("ip"));
        assert_eq!(known.ty("process.name"), Ty::Text);
        assert_eq!(known.ty("event.created"), Ty::Time);
        assert_eq!(known.ty("host.cpu.usage"), Ty::Double);
        assert_eq!(known.ty("no.such.field"), Ty::Unknown);
        assert_eq!(not.ty("process.pid"), Ty::Unknown);
        assert_eq!(known.ty("@timestamp"), Ty::Time);
        assert_eq!(not.ty("@timestamp"), Ty::Time);
    }

    #[test]
    fn a_float_is_one_that_ecs_holds_as_a_float() {
        let float = "host.risk.calculated_score_norm";
        assert!(over("", true).is_float(float));
        assert!(!over("", false).is_float(float));
        assert!(!over("", true).is_float("process.pid"));
        // A `scaled_float` is another type.
        assert!(!over("", true).is_float("host.cpu.usage"));
        assert!(!over("", true).is_float("no.such.field"));
    }
}
