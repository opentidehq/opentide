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
//! Verus: out of scope (rule 4): it reads `rowan` trees; `crate::seal` checks what
//! comes out

use opentide_core::ByteSpan;
use opentide_eql::reading::{field, span, string_value};
use opentide_eql::{Catalog, SyntaxKind as K, SyntaxNode};

use super::value::{
    Literal, Reading, expression, glob, in_both_cases, letters_folded, literally, wild,
};
use crate::esql::value::{Ty, address, has_every_ipv4, number, stored};
use crate::form::{Argument, Boxed, Constant, Op, Predicate, Term, Unknown, Why};
use crate::profile::{Given, Lowers};
use crate::seal::Connective;
use crate::session::Session;
use crate::words::{Case, Depends, Dialect, OnFailure, Repeats, Span, Truth, Wildcards};

/// The nodes in a node.
pub fn inside(node: &SyntaxNode) -> Vec<SyntaxNode> {
    node.children().collect()
}

/// Whether a node has a token of a kind.
pub fn has(node: &SyntaxNode, kind: K) -> bool {
    node.children_with_tokens().any(|c| c.kind() == kind)
}

/// The most terms of a run of `+` or `*`: each is a level in the module, which
/// nests no deeper than 64.
const LONGEST: usize = 32;

/// What parentheses hold.
pub fn bare(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    while node.kind() == K::PARENTHESIZED_EXPRESSION {
        match node.children().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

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
pub fn settled(node: &SyntaxNode, source: &str) -> Settled {
    let node = bare(node);
    match node.kind() {
        K::BOOLEAN => Settled::Is(node.text() == "true"),
        K::NOT_EXPRESSION => match inside(&node).first().map(|n| settled(n, source)) {
            Some(Settled::Is(is)) => Settled::Is(!is),
            Some(other) => other,
            None => Settled::Unsure,
        },
        K::AND_EXPRESSION | K::OR_EXPRESSION => {
            let decides = Settled::Is(node.kind() == K::OR_EXPRESSION);
            let parts: Vec<_> = inside(&node).iter().map(|n| settled(n, source)).collect();
            [decides, Settled::Unsure, Settled::No]
                .into_iter()
                .find(|one| parts.contains(one))
                .unwrap_or(Settled::Is(node.kind() == K::AND_EXPRESSION))
        }
        _ => {
            let mut fields = node.descendants().filter(|n| n.kind() == K::FIELD);
            let sure = |n: SyntaxNode| field(&n, source).is_some_and(|(_, optional)| !optional);
            if fields.any(sure) {
                return Settled::No;
            }
            let parts: Vec<_> = inside(&node).iter().map(bare).collect();
            match (node.kind(), parts.as_slice()) {
                (K::COMPARISON, [left, right]) if has(&node, K::EQ_EQ) => {
                    let of = |n: &SyntaxNode| literal_of(n, source);
                    of(left)
                        .zip(of(right))
                        .map_or(Settled::Unsure, |(left, right)| {
                            Settled::Is(match (&left, &right) {
                                (Literal::Int(n), Literal::Real(x, _))
                                | (Literal::Real(x, _), Literal::Int(n)) => {
                                    n.to_string() == x.to_string()
                                }
                                _ => left == right,
                            })
                        })
                }
                _ => Settled::Unsure,
            }
        }
    }
}

/// The parts of a chain of one connective, whatever its parentheses.
pub fn chain(node: &SyntaxNode, kind: K) -> Vec<SyntaxNode> {
    let mut out = Vec::new();
    let mut stack: Vec<SyntaxNode> = inside(node);
    stack.reverse();
    while let Some(part) = stack.pop() {
        let part = bare(&part);
        if part.kind() == kind {
            stack.extend(inside(&part).into_iter().rev());
        } else {
            out.push(part);
        }
    }
    out
}

/// Tells the session of every connective in a tree.
pub fn connectives(s: &mut Session<'_>, root: &SyntaxNode) {
    for node in root.descendants() {
        let what = match node.kind() {
            K::AND_EXPRESSION => Connective::All,
            K::OR_EXPRESSION => Connective::Any,
            K::NOT_EXPRESSION => Connective::Not,
            _ => continue,
        };
        if node.ancestors().any(|n| n.kind() == K::JOIN) {
            // The whole query is one box.
            continue;
        }
        if what == Connective::Not {
            let of: Vec<_> = inside(&node).iter().map(|n| span(&bare(n))).collect();
            s.connective(span(&node), what, &of);
            continue;
        }
        let mut above = node.parent();
        while let Some(parent) = &above {
            if parent.kind() != K::PARENTHESIZED_EXPRESSION {
                break;
            }
            above = parent.parent();
        }
        if above.is_some_and(|parent| parent.kind() == node.kind()) {
            continue;
        }
        let of: Vec<_> = chain(&node, node.kind()).iter().map(span).collect();
        s.connective(span(&node), what, &of);
    }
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

/// A value, and its type.
struct Val {
    term: Term,
    ty: Ty,
}

impl Val {
    const fn new(term: Term, ty: Ty) -> Self {
        Self { term, ty }
    }
}

/// What a condition computes with, gathered while it is read.
#[derive(Default)]
struct Reads {
    /// The columns whose values a script goes through, one for each time it names
    /// one: `n - n` takes two values of `n`. `None` where the index is asked
    /// instead.
    script: Option<Vec<String>>,
    /// The optional fields.
    optional: Vec<String>,
    /// Whether it reads another field.
    sure: bool,
}

/// One query's conditions at work.
pub struct Lower<'q> {
    /// The draft.
    pub s: Session<'q>,
    /// The query.
    pub source: &'q str,
    /// Whether every index holds documents of ECS.
    ecs: bool,
    reads: Reads,
    /// The key of a step, and that of the step whose condition is asked of it too.
    pub renamed: Option<(String, String)>,
}

/// A box of a call that nothing but its arguments decides.
fn pure(name: &str, args: Vec<Term>) -> Term {
    let mut of = Boxed::new(
        name,
        Why::Unsupported,
        args.into_iter().map(Argument::Of).collect(),
    );
    of.reads = Some(Depends::Args);
    of.same_answer = Some(Repeats::Always);
    of.on_failure = Some(OnFailure::Missing);
    Term::boxed(of)
}

fn test(of: Term, op: Op, values: Vec<Term>) -> Predicate {
    Predicate::test(of, op, values, Truth::False)
}

/// One of some, which none is where there are none.
fn any_of(mut of: Vec<Predicate>) -> Predicate {
    if of.is_empty() {
        return Predicate::literal(Truth::False);
    }
    match (of.pop(), of.is_empty()) {
        (Some(only), true) => only,
        (last, _) => {
            of.extend(last);
            Predicate::some_of(of)
        }
    }
}

fn negated(of: Predicate) -> Predicate {
    Predicate::not(Predicate::settle(of))
}

fn utf16(of: Term) -> Term {
    Term::call("length", vec![of]).with("unit", "utf16")
}

fn whole(n: i64) -> Term {
    Term::constant(Constant::Int(n))
}

impl<'q> Lower<'q> {
    /// One for a query.
    pub fn new(s: Session<'q>, source: &'q str, ecs: bool) -> Self {
        Self {
            s,
            source,
            ecs,
            reads: Reads::default(),
            renamed: None,
        }
    }

    /// The text of a node.
    pub fn text(&self, node: &SyntaxNode) -> &'q str {
        let at = span(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    /// Why a value is open, for one field where the answer goes by it.
    pub fn unknown(&self, name: &str, field: Option<&str>) -> Unknown {
        let mut of = self.s.profile.unknown(name);
        if let Some(field) = field {
            of.id = format!("{}:{field}", of.id);
        }
        of
    }

    /// A field as a column of the event.
    pub fn column(&self, name: &str) -> Term {
        Term::field(&self.stored(name), None)
    }

    fn stored(&self, name: &str) -> String {
        let name = match &self.renamed {
            Some((from, to)) if from == name => to,
            _ => name,
        };
        if name == "@timestamp" {
            "$time".to_owned()
        } else {
            stored(name)
        }
    }

    fn ty(&self, name: &str) -> Ty {
        if name == "@timestamp" {
            return Ty::Time;
        }
        let known = self.ecs.then(|| opentide_ecs::field(name)).flatten();
        known.map_or(Ty::Unknown, |field| Ty::mapped(&field.type_name))
    }

    /// The condition of a `where`, as what it selects.
    pub fn filter(&mut self, node: &SyntaxNode) -> Predicate {
        self.condition(node).selects()
    }

    fn placed(&self, of: Predicate, at: ByteSpan) -> Predicate {
        of.at(self.s.place(at), self.s.via())
    }

    fn condition(&mut self, node: &SyntaxNode) -> Cond {
        let node = bare(node);
        let at = span(&node);
        let cond = match node.kind() {
            K::AND_EXPRESSION => {
                let parts: Vec<_> = chain(&node, K::AND_EXPRESSION)
                    .iter()
                    .map(|n| self.condition(n))
                    .collect();
                let safe = parts.iter().all(|p| p.safe);
                let mut holds = Vec::new();
                let mut has = Vec::new();
                for part in parts {
                    holds.push(part.holds);
                    has.extend(part.has);
                }
                Cond {
                    holds: Predicate::all(holds),
                    has: (!has.is_empty()).then(|| Predicate::all(has)),
                    safe,
                }
            }
            K::OR_EXPRESSION => {
                let nodes = chain(&node, K::OR_EXPRESSION);
                let parts: Vec<_> = nodes.iter().map(|n| self.condition(n)).collect();
                let has: Option<Vec<_>> = parts
                    .iter()
                    .map(|p| p.has.as_ref().map(Predicate::again))
                    .collect();
                let parts = parts.into_iter().zip(&nodes);
                let parts = parts.map(|(part, n)| self.placed(part.selects(), span(n)));
                Cond {
                    holds: Predicate::some_of(parts.collect()),
                    has: has.map(any_of),
                    safe: true,
                }
            }
            K::NOT_EXPRESSION => match inside(&node).first() {
                Some(of) => {
                    let of = self.condition(of);
                    let safe = of.has.is_none();
                    Cond {
                        holds: negated(of.holds),
                        has: of.has,
                        safe,
                    }
                }
                None => Cond::sure(Predicate::truth(pure("not", Vec::new()))),
            },
            _ => self.leaf(&node),
        };
        Cond {
            holds: self.placed(cond.holds, at),
            ..cond
        }
    }

    /// A condition without connectives.
    fn leaf(&mut self, node: &SyntaxNode) -> Cond {
        match node.kind() {
            K::COMPARISON => self.comparison(node),
            K::PREDICATE_EXPRESSION => self.predicate(node),
            K::FUNCTION_CALL => self.called(node),
            K::BOOLEAN => {
                let is = self.text(node) == "true";
                Cond::sure(Predicate::literal(if is {
                    Truth::True
                } else {
                    Truth::False
                }))
            }
            K::NULL => Cond::none(),
            K::FIELD => self.asked(false, true, |lower| {
                let of = lower.value(node).term;
                test(of, Op::Eq(None), vec![Literal::Bool(true).term()])
            }),
            _ => {
                let of = pure(self.text(node), Vec::new());
                Cond::sure(Predicate::settle(Predicate::truth(of)))
            }
        }
    }

    /// A condition the index is asked, or one a script computes from each
    /// combination of the values its fields have. `nothing` says that it has no
    /// answer where every field it reads is optional and without a mapping.
    fn asked(
        &mut self,
        script: bool,
        nothing: bool,
        make: impl FnOnce(&mut Self) -> Predicate,
    ) -> Cond {
        self.reads = Reads {
            script: script.then(Vec::new),
            ..Reads::default()
        };
        let mut holds = make(self);
        let reads = std::mem::take(&mut self.reads);
        for (n, column) in reads.script.unwrap_or_default().iter().enumerate().rev() {
            holds = Predicate::some(Term::field(column, None), &element(n), holds);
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
    fn mapped(&self, fields: &[String]) -> Predicate {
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
        Predicate::open(&self.unknown("unmapped", Some(name)), mapped, not)
    }

    /// What `!=` and `not in` give: the answer turned around.
    fn turned(of: Cond, negate: bool) -> Cond {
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
    fn folds(&self) -> Case {
        if self.reads.script.is_some() {
            Case::Simple
        } else {
            Case::Ascii
        }
    }

    // Comparisons ------------------------------------------------------------

    fn comparison(&mut self, node: &SyntaxNode) -> Cond {
        let parts: Vec<_> = inside(node).iter().map(bare).collect();
        let [left, right] = parts.as_slice() else {
            let of = pure(self.text(node), Vec::new());
            return Cond::sure(Predicate::settle(Predicate::truth(of)));
        };
        let operator = node
            .children_with_tokens()
            .map(|c| c.kind())
            .find(|k| {
                matches!(
                    k,
                    K::EQ_EQ | K::NOT_EQ | K::LT | K::LT_EQ | K::GT | K::GT_EQ
                )
            })
            .unwrap_or(K::EQ_EQ);
        // `5 < n` is `n > 5`.
        let (left, right, operator) = if reads_a_field(right) && !reads_a_field(left) {
            let turned = match operator {
                K::LT => K::GT,
                K::LT_EQ => K::GT_EQ,
                K::GT => K::LT,
                K::GT_EQ => K::LT_EQ,
                same => same,
            };
            (right, left, turned)
        } else {
            (left, right, operator)
        };
        if reads_a_field(right) {
            // Elasticsearch refuses a comparison of two fields.
            return self.asked(false, false, |lower| {
                let args = vec![lower.value(left).term, lower.value(right).term];
                Predicate::settle(Predicate::truth(pure(node_operator(operator), args)))
            });
        }
        let literal = self.literal(right);
        if let (K::EQ_EQ | K::NOT_EQ, Some(literal)) = (operator, &literal)
            && self.is_condition(left)
        {
            return self.against_truth(left, literal, operator == K::NOT_EQ);
        }
        let script = left.kind() != K::FIELD;
        if literal == Some(Literal::Null) {
            return self.with_null(left, operator, script);
        }
        if left.kind() == K::NULL && !matches!(operator, K::EQ_EQ | K::NOT_EQ) {
            return Cond::none();
        }
        let nulls = nulls_in(left, self.source);
        if !matches!(nulls, Nulls::None) {
            return self.around_null(&nulls, left, right, operator);
        }
        self.compared(left, right, operator, literal)
    }

    /// A sum with `null` in it, or with an optional field beside another. The
    /// planner solves it for the other field, and what comes of that is not
    /// followed.
    fn around_null(
        &mut self,
        nulls: &Nulls,
        left: &SyntaxNode,
        right: &SyntaxNode,
        operator: K,
    ) -> Cond {
        let boxed = self.asked(false, false, |lower| {
            let args = vec![lower.value(left).term, lower.value(right).term];
            Predicate::settle(Predicate::truth(pure(node_operator(operator), args)))
        });
        let Nulls::Field(name) = nulls else {
            return boxed;
        };
        let literal = self.literal(right);
        let of = self.compared(left, right, operator, literal);
        let there = Predicate::all(vec![
            Predicate::present(self.column(name)),
            of.holds.again(),
        ]);
        let holds = self.by_mapping(name, of.holds, boxed.holds);
        // An event that has the field is in an index.
        Cond::sure(any_of(vec![there, holds]))
    }

    fn compared(
        &mut self,
        left: &SyntaxNode,
        right: &SyntaxNode,
        operator: K,
        literal: Option<Literal>,
    ) -> Cond {
        let script = left.kind() != K::FIELD;
        match operator {
            K::EQ_EQ | K::NOT_EQ => {
                let is = self.asked(script, false, |lower| {
                    let of = lower.value(left);
                    match literal {
                        Some(literal) => lower.equal(&of, &literal),
                        None => {
                            let value = lower.value(right).term;
                            test(of.term, Op::Eq(None), vec![value])
                        }
                    }
                });
                Self::turned(is, operator == K::NOT_EQ)
            }
            _ => self.asked(script, true, |lower| {
                let of = lower.value(left);
                match literal {
                    Some(literal) => lower.ordered(&of, operator, &literal),
                    None => {
                        let value = lower.value(right).term;
                        test(of.term, order(operator), vec![value])
                    }
                }
            }),
        }
    }

    /// `x == null` asks whether `x` has no value and `x != null` whether it has one.
    /// So does `x < null` of a field, for the index is asked for a range without an
    /// end; a computed value is not before or after `null`.
    fn with_null(&mut self, of: &SyntaxNode, operator: K, script: bool) -> Cond {
        if !matches!(operator, K::EQ_EQ | K::NOT_EQ) {
            if !reads_a_field(of) {
                return Cond::none();
            }
            return self.asked(script, true, |lower| {
                let of = lower.value(of).term;
                if script {
                    Predicate::literal(Truth::False)
                } else {
                    Predicate::present(of)
                }
            });
        }
        let negate = operator == K::NOT_EQ;
        if !script {
            let has = Predicate::present(self.value(of).term);
            return Cond::sure(if negate { has } else { Predicate::not(has) });
        }
        // A script gives null for a missing field, and where it computes none.
        let mut none = Vec::new();
        for (name, _) in fields_in(of, self.source) {
            none.push(Predicate::not(Predicate::present(self.column(&name))));
        }
        let computed = self.asked(true, false, |lower| {
            Predicate::not(Predicate::present(lower.value(of).term))
        });
        none.push(computed.holds);
        let is = any_of(none);
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// A condition compared with a literal.
    fn against_truth(&mut self, node: &SyntaxNode, literal: &Literal, negate: bool) -> Cond {
        let at = span(node);
        let whether = match literal {
            Literal::Bool(whether) => *whether,
            Literal::Null
                if matches!(
                    node.kind(),
                    K::FUNCTION_CALL | K::COMPARISON | K::PREDICATE_EXPRESSION
                ) && !has(node, K::NOT_EQ)
                    && !has(node, K::NOT_KW)
                    && inside(node).iter().all(|n| {
                        !n.descendants()
                            .any(|n| matches!(n.kind(), K::NULL | K::COMPARISON))
                    }) =>
            {
                // It is null where a field it reads has no value; but `==` is
                // false, not null, where no index has the field.
                let definite = has(node, K::EQ_EQ) || self.is_one_text(node);
                let mut each = Vec::new();
                for (name, optional) in fields_in(node, self.source) {
                    let lacks = Predicate::not(Predicate::present(self.column(&name)));
                    each.push(if definite && optional {
                        Predicate::all(vec![lacks, self.mapped(&[name])])
                    } else {
                        lacks
                    });
                }
                let is = any_of(each);
                return Cond::sure(if negate { negated(is) } else { is });
            }
            _ => {
                let of = Term::bool(self.condition(node).holds);
                let operator = if negate { "!=" } else { "==" };
                let of = Predicate::truth(pure(operator, vec![of, literal.term()]));
                return Cond::sure(Predicate::settle(of));
            }
        };
        let of = self.condition(node);
        // A node of its own, since the comparison has another place.
        let holds = Predicate::settle(self.placed(of.holds, at));
        if node.kind() == K::AND_EXPRESSION {
            // Without an answer to one of its parts there is none to the whole.
            return Cond {
                holds: if whether == negate {
                    negated(holds)
                } else {
                    holds
                },
                has: of.has,
                safe: false,
            };
        }
        // Without an answer it is neither, so `== false` does not hold.
        let is = if whether {
            Cond {
                holds,
                has: of.has,
                safe: of.safe,
            }
            .selects()
        } else {
            Cond {
                holds: negated(holds),
                safe: of.has.is_none(),
                has: of.has,
            }
            .selects()
        };
        Cond::sure(if negate { negated(is) } else { is })
    }

    /// Whether a node is a condition and not a value.
    fn is_condition(&self, node: &SyntaxNode) -> bool {
        match node.kind() {
            K::AND_EXPRESSION
            | K::OR_EXPRESSION
            | K::NOT_EXPRESSION
            | K::COMPARISON
            | K::PREDICATE_EXPRESSION => true,
            K::FUNCTION_CALL => {
                let (name, _) = self.function(node);
                matches!(
                    name.as_str(),
                    "startsWith" | "endsWith" | "stringContains" | "cidrMatch"
                )
            }
            _ => false,
        }
    }

    /// Whether a value is what a literal stands for beside it.
    fn equal(&self, of: &Val, literal: &Literal) -> Predicate {
        let mut values = Vec::new();
        let mut tests = Vec::new();
        for reading in self.readings(of, literal) {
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

    /// What a literal stands for beside a value. Beside one that is computed it is
    /// only itself.
    fn readings(&self, of: &Val, literal: &Literal) -> Vec<Reading> {
        if self.reads.script.is_some() {
            vec![Reading::Value(literal.term())]
        } else {
            literal.beside(of.ty)
        }
    }

    /// Whether a value is before or after a literal.
    fn ordered(&self, of: &Val, operator: K, literal: &Literal) -> Predicate {
        let boxed = || {
            let args = vec![of.term.again(), literal.term()];
            Predicate::settle(Predicate::truth(pure(node_operator(operator), args)))
        };
        let mut tests = Vec::new();
        let mut version = false;
        for reading in self.readings(of, literal) {
            match reading {
                Reading::Beyond(after) => {
                    if after == matches!(operator, K::LT | K::LT_EQ) {
                        let any = Predicate::literal(Truth::True);
                        tests.push(only_of(of, "time", any));
                    }
                }
                Reading::Unread if of.ty == Ty::Unknown => {
                    tests.push(boxed_at_times(node_operator(operator), of, literal));
                }
                Reading::Value(value) => {
                    tests.push(test(of.term.again(), order(operator), vec![value]));
                }
                // After a day is after its last moment, and before it before its
                // first.
                Reading::Span(from, to) => {
                    let (op, at) = match operator {
                        K::LT => (Op::Lt, from),
                        K::LT_EQ => (Op::Lt, to),
                        K::GT => (Op::Ge, to),
                        _ => (Op::Ge, from),
                    };
                    let at = Term::constant(Constant::Time(at));
                    tests.push(test(of.term.again(), op, vec![at]));
                }
                Reading::Moment(at) => {
                    tests.push(test(of.term.again(), order(operator), vec![at]));
                }
                Reading::Network(_) if of.ty == Ty::Unknown => {
                    let args = vec![Term::element("t"), literal.term()];
                    let one = Predicate::truth(pure(node_operator(operator), args));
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
            (true, _) => {
                let why = self.unknown("version", None);
                Predicate::open(&why, plain, boxed())
            }
        }
    }

    // `in`, `:`, `like` and `regex` ------------------------------------------

    fn predicate(&mut self, node: &SyntaxNode) -> Cond {
        let parts: Vec<_> = inside(node).iter().map(bare).collect();
        let Some((left, values)) = parts.split_first() else {
            let of = pure(self.text(node), Vec::new());
            return Cond::sure(Predicate::settle(Predicate::truth(of)));
        };
        let negate = has(node, K::NOT_KW);
        let operator = [
            K::IN_KW,
            K::IN_TILDE,
            K::COLON,
            K::LIKE_KW,
            K::LIKE_TILDE,
            K::REGEX_KW,
            K::REGEX_TILDE,
        ]
        .into_iter()
        .find(|kind| has(node, *kind))
        .unwrap_or(K::COLON);
        let script = left.kind() != K::FIELD;
        let literals: Option<Vec<Literal>> = values.iter().map(|n| self.literal(n)).collect();
        let texts: Option<Vec<String>> = literals.as_ref().and_then(|all| {
            all.iter()
                .filter(|l| **l != Literal::Null)
                .map(|l| match l {
                    Literal::Text(text) => Some(text.clone()),
                    _ => None,
                })
                .collect()
        });
        let folded = matches!(
            operator,
            K::IN_TILDE | K::COLON | K::LIKE_TILDE | K::REGEX_TILDE
        );
        if texts.as_ref().is_some_and(Vec::is_empty) && values.iter().any(|n| n.kind() == K::NULL) {
            // Only `null`: neither `in` nor `not in`.
            return Cond::none();
        }
        let pattern = matches!(operator, K::COLON | K::LIKE_KW | K::LIKE_TILDE);
        let regex = matches!(operator, K::REGEX_KW | K::REGEX_TILDE);
        let every = texts.as_ref().is_some_and(|texts| {
            if regex {
                opentide_lucene::regexp::matches_everything(&texts.join("|")) == Some(true)
            } else {
                // The index is asked for each pattern of a list.
                pattern && (script || texts.len() == 1) && texts.iter().any(|t| any_text(t))
            }
        });
        if every {
            // It has a value, whichever.
            let has = self.asked(script, false, |lower| {
                Predicate::present(lower.value(left).term)
            });
            return Self::turned(has, negate);
        }
        let equals = self.is_one_text(node);
        let of = self.asked(script, !equals, |lower| {
            let of = lower.value(left);
            // What reads no field is compared as it is, but with a plain text.
            let constant = !reads_a_field(left);
            let case = if folded { lower.folds() } else { Case::Exact };
            let boxed = |lower: &mut Self| {
                let mut args = vec![of.term.again()];
                args.extend(values.iter().map(|n| lower.value(n).term));
                Predicate::settle(Predicate::truth(pure(node_operator(operator), args)))
            };
            match (operator, literals, texts) {
                (K::IN_KW, Some(all), _) => {
                    let all = all.iter().filter(|l| **l != Literal::Null);
                    let all = all.map(Literal::term).collect();
                    test(of.term, Op::Eq(None), all)
                }
                (K::IN_TILDE, _, Some(texts)) => {
                    let texts = texts.iter().map(|t| Term::text(t)).collect();
                    test(of.term, Op::Eq(Some(case.into())), texts)
                }
                (K::COLON | K::LIKE_KW | K::LIKE_TILDE, _, Some(texts)) => {
                    // `like` finds no empty text in the index.
                    let empty = script || operator == K::COLON;
                    let texts: Vec<_> = texts
                        .into_iter()
                        .filter(|t| empty || !t.is_empty())
                        .collect();
                    lower.patterns(&of.term, folded, constant, &texts)
                }
                // An empty pattern among others is read in its own way.
                (K::REGEX_KW | K::REGEX_TILDE, _, Some(texts))
                    if texts.len() == 1 || texts.iter().all(|t| !t.is_empty()) =>
                {
                    let case = if folded && !constant {
                        Case::Ascii
                    } else {
                        Case::Exact
                    };
                    lower
                        .expressions(&of.term, case, &texts)
                        .unwrap_or_else(|| boxed(lower))
                }
                _ => boxed(lower),
            }
        });
        Self::turned(of, negate)
    }

    /// Whether an operator with a pattern is `==`: `like "a"`, and a `regex` that
    /// one text alone matches.
    fn is_one_text(&self, node: &SyntaxNode) -> bool {
        let texts: Option<Vec<String>> = inside(node)
            .iter()
            .skip(1)
            .map(|n| match self.literal(&bare(n)) {
                Some(Literal::Text(text)) => Some(text),
                _ => None,
            })
            .collect();
        let texts = texts.filter(|texts| !texts.is_empty()).unwrap_or_default();
        if has(node, K::LIKE_KW) {
            !texts.is_empty() && texts.iter().all(|t| !wild(t) && !t.is_empty())
        } else if let (true, [only]) = (has(node, K::REGEX_KW), texts.as_slice()) {
            opentide_lucene::regexp::the_one_text(only).is_some()
        } else {
            false
        }
    }

    /// Whether a value matches one of some regular expressions. `None` where no
    /// node says it.
    fn expressions(&self, of: &Term, case: Case, texts: &[String]) -> Option<Predicate> {
        let terms = |texts: &[String]| texts.iter().map(|t| Term::text(t)).collect();
        if self.reads.script.is_none() {
            let as_written =
                matches!(case, Case::Exact) || texts.iter().all(|t| letters_folded(t).is_none());
            let (case, texts) = if as_written {
                (case, texts.to_vec())
            } else {
                let each = texts
                    .iter()
                    .map(|t| letters_folded(t).unwrap_or_else(|| in_both_cases(t)));
                (Case::Exact, each.collect())
            };
            let op = Op::Regex(case.into(), Dialect::Lucene, "s", Span::Whole);
            return Some(test(of.again(), op, terms(&texts)));
        }
        // A script compares with a text where only that one matches, and else has
        // Java read the pattern.
        if let [only] = texts
            && let Some(text) = opentide_lucene::regexp::the_one_text(only)
        {
            let case = (!matches!(case, Case::Exact)).then(|| Case::Simple.into());
            return Some(test(of.again(), Op::Eq(case), vec![Term::text(&text)]));
        }
        texts.iter().all(|t| in_java(t)).then(|| {
            let op = Op::Regex(case.into(), Dialect::Java, "", Span::Whole);
            test(of.again(), op, terms(texts))
        })
    }

    /// Whether a value matches one of some patterns, or is one of the texts among
    /// them. A wildcard beside a constant minds the letter case, whatever the
    /// operator.
    fn patterns(&self, of: &Term, folded: bool, constant: bool, texts: &[String]) -> Predicate {
        let (wild, plain): (Vec<_>, Vec<_>) = texts.iter().partition(|t| wild(t));
        let mut found = Vec::new();
        if !plain.is_empty() {
            let op = Op::Eq(folded.then(|| self.folds().into()));
            let plain = plain.iter().map(|t| Term::text(t)).collect();
            found.push(test(of.again(), op, plain));
        }
        if !wild.is_empty() {
            let case = if folded && !constant {
                Case::Ascii
            } else {
                Case::Exact
            };
            // A script makes a regular expression of the pattern.
            let script = self.reads.script.is_some();
            let (op, says): (_, fn(&str) -> String) = if script {
                let op = Op::Regex(case.into(), Dialect::Re2, "", Span::Whole);
                (op, expression)
            } else {
                (Op::Glob(case.into(), Wildcards::StarMark), glob)
            };
            let wild = wild.iter().map(|t| Term::text(&says(t))).collect();
            found.push(test(of.again(), op, wild));
        }
        any_of(found)
    }

    // Functions --------------------------------------------------------------

    /// The name of a function as the catalogue has it, and whether the call
    /// ignores letter case (`endsWith~`).
    fn function(&self, node: &SyntaxNode) -> (String, bool) {
        let name = inside(node)
            .into_iter()
            .find(|n| matches!(n.kind(), K::IDENTIFIER | K::CASE_INSENSITIVE_NAME));
        let raw = name.map(|n| self.text(&n)).unwrap_or_default();
        let bare = raw.trim_end_matches('~');
        let known = Catalog::cached().function(bare);
        let name = known.map_or_else(|| bare.to_owned(), |f| f.name.clone());
        (name, raw.ends_with('~'))
    }

    fn arguments(node: &SyntaxNode) -> Vec<SyntaxNode> {
        let args = inside(node).into_iter();
        let args =
            args.skip_while(|n| !matches!(n.kind(), K::IDENTIFIER | K::CASE_INSENSITIVE_NAME));
        args.skip(1).map(|n| bare(&n)).collect()
    }

    /// A function as a condition.
    fn called(&mut self, node: &SyntaxNode) -> Cond {
        let (name, folded) = self.function(node);
        let args = Self::arguments(node);
        let first_is_field = args.first().is_some_and(|n| n.kind() == K::FIELD);
        let literals: Option<Vec<Literal>> = args.iter().skip(1).map(|n| self.literal(n)).collect();
        let texts: Option<Vec<String>> = literals.and_then(|all| {
            let texts = all.into_iter().map(|l| match l {
                Literal::Text(text) => Some(text),
                _ => None,
            });
            texts.collect()
        });
        let script = !(first_is_field && args.iter().skip(1).all(|n| !reads_a_field(n)));
        self.asked(script, true, |lower| {
            let case = if folded { lower.folds() } else { Case::Exact };
            let boxed = |lower: &mut Self| {
                let args = args.iter().map(|n| lower.value(n).term).collect();
                Predicate::settle(Predicate::truth(pure(&name, args)))
            };
            match (name.as_str(), args.as_slice(), &texts) {
                // The index reads the text that comes of a call, as a pattern too.
                (_, _, None) if !script => boxed(lower),
                // A script finds an empty text in none.
                ("stringContains", _, Some(texts))
                    if script && texts.iter().all(String::is_empty) =>
                {
                    Predicate::literal(Truth::False)
                }
                ("cidrMatch", [of, ..], Some(networks)) if !networks.is_empty() => {
                    let of = lower.value(of).term;
                    in_networks(&of, networks.clone(), true)
                }
                ("startsWith" | "endsWith" | "stringContains", [of, what], _) => {
                    let of = lower.value(of).term;
                    // The index is asked for a pattern with the text in it, whose
                    // wildcards it reads.
                    if let ("endsWith" | "stringContains", false, Some([text])) =
                        (name.as_str(), script, texts.as_deref())
                        && text.contains(['*', '?', '\\'])
                    {
                        let end = if name == "endsWith" { "" } else { "*" };
                        let pattern = escapes(&format!("*{text}{end}"));
                        let op = Op::Glob(case.into(), Wildcards::StarMark);
                        return test(of, op, vec![Term::text(&pattern)]);
                    }
                    let op = match name.as_str() {
                        "startsWith" => Op::Prefix(case.into()),
                        "endsWith" => Op::Suffix(case.into()),
                        _ => Op::Contains(case.into()),
                    };
                    let what = lower.value(what).term;
                    test(of, op, vec![what])
                }
                _ => boxed(lower),
            }
        })
    }

    /// The literal a node is.
    fn literal(&self, node: &SyntaxNode) -> Option<Literal> {
        literal_of(node, self.source)
    }

    /// An expression as a value.
    fn value(&mut self, node: &SyntaxNode) -> Val {
        let node = bare(node);
        let val = self.value_of(&node);
        let at = self.s.place(span(&node));
        Val::new(val.term.at(at, self.s.via()), val.ty)
    }

    fn value_of(&mut self, node: &SyntaxNode) -> Val {
        if let Some(literal) = self.literal(node) {
            return Val::new(literal.term(), literal.ty());
        }
        match node.kind() {
            K::FIELD => match field(node, self.source) {
                Some((name, optional)) => self.read(&name, optional),
                None => Val::new(pure(self.text(node), Vec::new()), Ty::Unknown),
            },
            K::UNARY_EXPRESSION => {
                let of = inside(node).first().map(|n| self.value(n));
                match of {
                    Some(of) if has(node, K::MINUS) => {
                        let term = Term::call("multiply", vec![of.term, whole(-1)]);
                        Val::new(term, of.ty)
                    }
                    Some(of) => of,
                    None => Val::new(pure("-", Vec::new()), Ty::Unknown),
                }
            }
            K::BINARY_EXPRESSION => self.computed(node),
            K::FUNCTION_CALL => {
                let (name, folded) = self.function(node);
                self.call(&name, folded, &Self::arguments(node))
            }
            _ => Val::new(pure(self.text(node), Vec::new()), Ty::Unknown),
        }
    }

    /// A field, or in a script the value of it that is read.
    fn read(&mut self, name: &str, optional: bool) -> Val {
        if !optional {
            self.reads.sure = true;
        } else if !self.reads.optional.iter().any(|n| n == name) {
            self.reads.optional.push(name.to_owned());
        }
        let ty = self.ty(name);
        let column = self.stored(name);
        let term = match &mut self.reads.script {
            Some(columns) => {
                columns.push(column);
                Term::element(&element(columns.len() - 1))
            }
            None => Term::field(&column, None),
        };
        Val::new(term, ty)
    }

    /// A run of `+` and `-`, or of `*`, `/` and `%`, from the left.
    fn computed(&mut self, node: &SyntaxNode) -> Val {
        if inside(node).len() > LONGEST {
            let text = Term::text(self.text(node));
            return Val::new(pure("+", vec![text]), Ty::Unknown);
        }
        let mut so_far: Option<Val> = None;
        let mut operator = "add";
        for part in node.children_with_tokens() {
            match part.kind() {
                K::PLUS => operator = "add",
                K::MINUS => operator = "subtract",
                K::STAR => operator = "multiply",
                K::SLASH => operator = "divide",
                K::PERCENT => operator = "modulo",
                _ => {
                    let Some(next) = part.as_node() else { continue };
                    so_far = Some(match so_far.take() {
                        Some(left) => {
                            let divisor = self.literal(&bare(next));
                            let right = self.value(next);
                            self.arithmetic(operator, left, right, divisor.as_ref())
                        }
                        None => self.value(next),
                    });
                }
            }
        }
        so_far.unwrap_or_else(|| Val::new(pure("+", Vec::new()), Ty::Unknown))
    }

    fn arithmetic(&mut self, name: &str, left: Val, right: Val, divisor: Option<&Literal>) -> Val {
        let ty = match (left.ty, right.ty) {
            (Ty::Double, _) | (_, Ty::Double) => Ty::Double,
            (Ty::Int | Ty::Long, Ty::Int | Ty::Long) => Ty::Long,
            _ => Ty::Unknown,
        };
        let args = || vec![left.term.again(), right.term.again()];
        if matches!(name, "divide" | "modulo") {
            // The query fails where it divides by zero.
            let zero = match divisor {
                Some(Literal::Int(n)) => *n == 0,
                Some(Literal::Real(x, _)) => *x == 0.0,
                _ => true,
            };
            if zero {
                return Val::new(pure(name, args()), ty);
            }
            let cut = || Term::call(name, args()).with("result", "truncate");
            let term = match (name, ty) {
                ("modulo", _) | (_, Ty::Long) => cut(),
                (_, Ty::Double) => Term::call(name, args()).with("result", "real"),
                _ => {
                    let why = self.unknown("whole_numbers", None);
                    let real = Term::call(name, args()).with("result", "real");
                    Term::open(&why, cut(), real)
                }
            };
            return Val::new(term, ty);
        }
        Val::new(self.by_row(name, vec![left, right]).term, ty)
    }

    /// A function whose row is an expression, or a box.
    fn by_row(&self, name: &str, args: Vec<Val>) -> Val {
        let row = self.s.profile.row("function", name);
        let given: Vec<Given> = args
            .iter()
            .map(|arg| Given {
                term: arg.term.again(),
                test: None,
            })
            .collect();
        let made = row
            .filter(|row| matches!(row.lowers, Lowers::Term(_)))
            .and_then(|row| row.fill(&given));
        let ty = row
            .and_then(|row| row.gives.as_deref())
            .map_or(Ty::Unknown, Ty::read);
        let term = made.map_or_else(
            || pure(name, args.into_iter().map(|a| a.term).collect()),
            Term::from_json,
        );
        Val::new(term, ty)
    }

    fn call(&mut self, name: &str, folded: bool, args: &[SyntaxNode]) -> Val {
        let literals: Vec<_> = args.iter().map(|n| self.literal(n)).collect();
        let mut given: Vec<_> = args.iter().map(|n| self.value(n)).collect();
        let case = if folded { Case::Simple } else { Case::Exact };
        if matches!(name, "add" | "subtract" | "multiply" | "divide" | "modulo")
            && let ([_, divisor], [_, _]) = (literals.as_slice(), given.as_slice())
            && let (Some(right), Some(left)) = (given.pop(), given.pop())
        {
            return self.arithmetic(name, left, right, divisor.as_ref());
        }
        let made = match (name, given.as_slice(), literals.as_slice()) {
            ("string", [of], _) => printed(of),
            ("concat", [_, ..], _) => {
                let all: Option<Vec<_>> = given.iter().map(printed).collect();
                all.map(|all| Term::call("concat", all))
            }
            ("concat", [], _) => Some(Term::text("")),
            ("substring", [of, ..], [_, Some(Literal::Int(from))]) => {
                Some(cut(&of.term, *from, None))
            }
            ("substring", [of, ..], [_, Some(Literal::Int(from)), Some(Literal::Int(to))]) => {
                Some(cut(&of.term, *from, Some(*to)))
            }
            ("indexOf", [of, ..], [_, Some(Literal::Text(what)), rest @ ..])
                if !what.is_empty() =>
            {
                match rest {
                    [] => Some(place_of(of.term.again(), what, case)),
                    [Some(Literal::Int(from))] if *from <= 0 => {
                        Some(place_of(of.term.again(), what, case))
                    }
                    [Some(Literal::Int(from))] => {
                        let rest = cut(&of.term, *from, None);
                        let place = place_of(rest, what, case);
                        Some(Term::call("add", vec![place, whole(*from)]))
                    }
                    _ => None,
                }
            }
            (
                "between",
                [of, ..],
                [
                    _,
                    Some(Literal::Text(left)),
                    Some(Literal::Text(right)),
                    rest @ ..,
                ],
            ) if !left.is_empty() && !right.is_empty() => {
                let greedy = match rest {
                    [] => Some(false),
                    [Some(Literal::Bool(greedy))] => Some(*greedy),
                    _ => None,
                };
                greedy.map(|greedy| {
                    let run = if greedy { ".*" } else { ".*?" };
                    let (left, right) = (literally(left), literally(right));
                    captured(of.term.again(), &format!("{left}({run}){right}"), case)
                        .with("no_match", "empty")
                })
            }
            _ => None,
        };
        match made {
            Some(term) => Val::new(term, self.gives(name)),
            None => self.by_row(name, given),
        }
    }

    fn gives(&self, name: &str) -> Ty {
        let row = self.s.profile.row("function", name);
        row.and_then(|row| row.gives.as_deref())
            .map_or(Ty::Unknown, Ty::read)
    }
}

/// The name of the value of the `n`th field a script goes through.
fn element(n: usize) -> String {
    format!("v{}", n + 1)
}

/// The literal a node is.
fn literal_of(node: &SyntaxNode, source: &str) -> Option<Literal> {
    let at = span(node);
    let raw = source.get(at.start..at.end).unwrap_or_default();
    match node.kind() {
        K::NULL => Some(Literal::Null),
        K::BOOLEAN => Some(Literal::Bool(raw == "true")),
        K::STRING => string_value(raw).map(Literal::Text),
        K::NUMBER => written(raw),
        K::UNARY_EXPRESSION => {
            let of = inside(node);
            let [of] = of.as_slice() else { return None };
            let minus = if has(node, K::MINUS) { "-" } else { "" };
            let of = span(&bare(of));
            let digits = source.get(of.start..of.end)?;
            let digits = digits.starts_with(|c: char| c.is_ascii_digit() || c == '.');
            let raw = source.get(of.start..of.end)?;
            digits.then(|| written(&format!("{minus}{raw}"))).flatten()
        }
        _ => None,
    }
}

/// What of a sum is null before any event is read.
enum Nulls {
    None,
    /// The literal.
    Literal,
    /// An optional field beside another one, where no index has it.
    Field(String),
}

/// The `null` in a computation of numbers.
fn nulls_in(node: &SyntaxNode, source: &str) -> Nulls {
    let sum = |n: &SyntaxNode| n.kind() == K::BINARY_EXPRESSION;
    if !node.descendants().any(|n| sum(&n)) {
        return Nulls::None;
    }
    if node.descendants().any(|n| n.kind() == K::NULL) {
        return Nulls::Literal;
    }
    let fields = fields_in(node, source);
    match fields.iter().find(|(_, optional)| *optional) {
        Some((name, _)) if fields.len() > 1 => Nulls::Field(name.clone()),
        _ => Nulls::None,
    }
}

/// Whether a pattern is nothing but `*`.
fn any_text(pattern: &str) -> bool {
    !pattern.is_empty() && pattern.bytes().all(|b| b == b'*')
}

/// A test of those values of a field that have a type.
fn only_of(of: &Val, word: &str, then: Predicate) -> Predicate {
    let kind = Term::call("type_of", vec![Term::element("t")]);
    let is = test(kind, Op::Eq(None), vec![Term::text(word)]);
    let each = Predicate::all(vec![is, then]);
    Predicate::settle(Predicate::some(of.term.again(), "t", each))
}

/// A box of a comparison with a text that is some time, for the values that are
/// times where the type of the field is not known.
fn boxed_at_times(operator: &str, of: &Val, literal: &Literal) -> Predicate {
    let made = |of: Term| Predicate::truth(pure(operator, vec![of, literal.term()]));
    if of.ty == Ty::Unknown {
        only_of(of, "time", made(Term::element("t")))
    } else {
        Predicate::settle(made(of.term.again()))
    }
}

fn written(raw: &str) -> Option<Literal> {
    Some(match number(raw)?.0 {
        Constant::Int(n) => Literal::Int(n),
        Constant::Real(x) => Literal::Real(x, raw.to_owned()),
        _ => return None,
    })
}

/// Whether an expression reads a field.
fn reads_a_field(node: &SyntaxNode) -> bool {
    node.descendants().any(|n| n.kind() == K::FIELD)
}

/// The fields an expression reads, once each, and whether each is optional.
pub fn fields_in(node: &SyntaxNode, source: &str) -> Vec<(String, bool)> {
    let mut all: Vec<(String, bool)> = Vec::new();
    for node in node.descendants().filter(|n| n.kind() == K::FIELD) {
        if let Some((name, optional)) = field(&node, source)
            && !all.iter().any(|(known, _)| *known == name)
        {
            all.push((name, optional));
        }
    }
    all
}

fn order(operator: K) -> Op {
    match operator {
        K::LT => Op::Lt,
        K::LT_EQ => Op::Le,
        K::GT => Op::Gt,
        _ => Op::Ge,
    }
}

const fn node_operator(operator: K) -> &'static str {
    match operator {
        K::EQ_EQ => "==",
        K::NOT_EQ => "!=",
        K::LT => "<",
        K::LT_EQ => "<=",
        K::GT => ">",
        K::GT_EQ => ">=",
        K::IN_KW => "in",
        K::IN_TILDE => "in~",
        K::LIKE_KW => "like",
        K::LIKE_TILDE => "like~",
        K::REGEX_KW => "regex",
        K::REGEX_TILDE => "regex~",
        _ => ":",
    }
}

/// Whether an address is in one of some networks. An IPv4 address is the IPv6
/// one it maps to. `sure` says that the value is an address and no text.
fn in_networks(of: &Term, networks: Vec<String>, sure: bool) -> Predicate {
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

/// A value as `string` writes it. `None` where how it does is not one of the
/// module's own ways.
fn printed(of: &Val) -> Option<Term> {
    let text = || Term::call("cast", vec![of.term.again()]).with("to", "string");
    match of.ty {
        Ty::Text | Ty::Null => Some(of.term.again()),
        Ty::Int | Ty::Long | Ty::Bool | Ty::Ip => Some(text()),
        // A `double` and a date are written in Java's form.
        Ty::Unknown => {
            let kind = Term::call("type_of", vec![of.term.again()]);
            let own = vec![Term::text("real"), Term::text("time")];
            let java = pure("string", vec![of.term.again()]);
            let own = test(kind, Op::Eq(None), own);
            Some(Term::choose(vec![(own, java)], Some(text())))
        }
        _ => None,
    }
}

/// `substring`: a place before 0 counts from the end, and both are cut at the
/// ends.
fn cut(of: &Term, from: i64, to: Option<i64>) -> Term {
    let part = |from: Term, count: Term| {
        Term::call("substring", vec![of.again(), from, count]).with("unit", "utf16")
    };
    let length = || utf16(of.again());
    if from >= 0 {
        match to {
            None => return part(whole(from), length()),
            Some(to) if to >= 0 => return part(whole(from), whole((to - from).max(0))),
            Some(_) => {}
        }
    }
    let place = |n: i64| {
        if n >= 0 {
            whole(n)
        } else {
            let from_end = Term::call("add", vec![length(), whole(n)]);
            Term::call("greatest", vec![from_end, whole(0)])
        }
    };
    let end = to.map_or_else(length, place);
    let count = Term::call("subtract", vec![end, place(from)]);
    part(place(from), Term::call("greatest", vec![count, whole(0)]))
}

fn captured(of: Term, pattern: &str, case: Case) -> Term {
    Term::call("capture", vec![of])
        .with("pattern", pattern)
        .with("dialect", Dialect::Re2)
        .with("flags", "s")
        .with("case", case)
        .with("group", crate::form::int(1))
}

/// Where a text is in another, from 0; missing where it is not.
fn place_of(of: Term, what: &str, case: Case) -> Term {
    let pattern = format!("^(.*?){}", literally(what));
    utf16(captured(of, &pattern, case))
}

/// Whether a script's regular expression is one of Java's. The operators only
/// Lucene has mean something else there, and flags in the pattern have no place
/// in a node.
fn in_java(pattern: &str) -> bool {
    !pattern.contains(['@', '~', '&', '<', '>', '#', '"']) && !pattern.contains("(?")
}

/// A pattern of the index as the module writes one: `\` before any character is
/// that character, and at the end itself.
fn escapes(pattern: &str) -> String {
    let mut out = String::new();
    let mut chars = pattern.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(c @ ('*' | '?' | '\\')) => out.extend(['\\', c]),
                Some(c) => out.push(c),
                None => out.push_str(r"\\"),
            },
            c => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_backslash_in_a_pattern_takes_the_next_character() {
        assert_eq!(escapes(r"*y\z"), "*yz");
        assert_eq!(escapes(r"*y\\z\*"), r"*y\\z\*");
        assert_eq!(escapes(r"*y\"), r"*y\\");
    }

    #[test]
    fn a_pattern_with_an_operator_of_lucene_is_not_javas() {
        assert!(in_java(r"foo\s.*[0-9]"));
        for not in ["@", "~x", "a&b", "<1-5>", "a#", "\"a\"", "(?i)a"] {
            assert!(!in_java(not), "{not}");
        }
    }
}
