//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): a
//! plain tree of owned data, made from [`crate::analyze`]'s own.
//!
//! Parentheses are gone: a part's place is that of what they hold. A chain of one
//! connective is one part, whatever its parentheses. What the tree keeps of the text is
//! what a query writes and no variant names, so that a module can show it.
//!
//! Proved: what the plain tree is asked. That it is the one the text has is not: it is read
//! from a `rowan` tree.

use opentide_core::ByteSpan;
use rowan::WalkEvent;
use vstd::prelude::*;

use crate::Catalog;
use crate::parser;
use crate::syntax::{SyntaxKind as K, SyntaxNode};

/// How many parts a part may stand in, so that a reader of the tree may recurse on a small
/// stack: Elasticsearch takes more. A condition with one in more is [`Says::Other`] as a
/// whole.
pub const DEEPEST: usize = 128;

/// A query and its pipes.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Query {
    /// Where the query is, without its pipes.
    pub at: ByteSpan,
    /// What it asks for.
    pub asks: Asks,
    /// Its pipes, in order.
    pub pipes: Vec<Pipe>,
}

/// What a query asks for.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Asks {
    /// An event query, `category where condition`.
    Events(Events),
    /// `sequence`.
    Sequence(Sequence),
    /// `sample`.
    Sample(Sample),
    /// `join`, which Elasticsearch refuses: its text.
    Join(String),
}

/// `category where condition`, as a query or between brackets.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Events {
    /// Where it is, with its brackets where it has them.
    pub at: ByteSpan,
    /// The category asked for; `None` for `any`.
    pub category: Option<Category>,
    /// The condition after `where`; a query that parses has one.
    pub condition: Option<Expr>,
}

/// An event category.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Category {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Its name; of a string literal the value, and the text of one that is not read.
    pub name: String,
}

/// `sequence by ... with maxspan=... [...] [...] until [...]`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sequence {
    /// The text of the whole sequence, without its pipes.
    pub text: String,
    /// The keys every step has, `by` before the steps.
    pub by: Vec<Key>,
    /// `with maxspan=`.
    pub within: Option<Length>,
    /// The steps, in order.
    pub terms: Vec<Term>,
    /// What follows `until`.
    pub until: Option<Term>,
}

/// `sample by ... [...] [...]`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sample {
    /// The text of the whole sample, without its pipes.
    pub text: String,
    /// The keys every step has.
    pub by: Vec<Key>,
    /// The steps.
    pub terms: Vec<Term>,
}

/// The time of a `maxspan`, as written.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Length {
    /// The number.
    pub count: String,
    /// The unit after it.
    pub unit: Option<String>,
}

/// A step of a sequence or a sample.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Term {
    /// Where it is, with its keys and options.
    pub at: ByteSpan,
    /// What is between its brackets; a query that parses has it.
    pub events: Option<Events>,
    /// Its own keys.
    pub by: Vec<Key>,
    /// The number of `with runs=`, where it is one.
    pub runs: Option<i64>,
    /// Whether it has `![`, an event that must not be there.
    pub missing: bool,
}

/// One key after `by`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Key {
    /// Where the query writes it, with its parentheses.
    pub at: ByteSpan,
    /// The field it is, also in parentheses; `None` for anything else.
    pub field: Option<FieldName>,
    /// Its text.
    pub text: String,
    /// It as an expression.
    pub of: Expr,
}

/// The name of a field.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldName {
    /// The name, without its backticks and its `?`.
    pub name: String,
    /// Whether it is optional (`?user.id`).
    pub optional: bool,
}

/// A pipe, `| name arguments`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pipe {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// Its name.
    pub name: String,
    /// The first argument that is a number with nothing around it, where it is one of 32 bits.
    pub count: Option<u32>,
    /// Its arguments.
    pub args: Vec<Arg>,
}

/// An argument of a pipe.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arg {
    /// Its text, with its parentheses.
    pub text: String,
    /// It as an expression.
    pub of: Expr,
}

/// An expression, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it says.
    pub says: Says,
}

/// What an expression says.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Says {
    /// `a and b and c`: two parts or more, none of them an `and`.
    And(Vec<Expr>),
    /// `a or b or c`: two parts or more, none of them an `or`.
    Or(Vec<Expr>),
    /// `not a`.
    Not(Box<Expr>),
    /// `a == b`, `a < b` and the like.
    Compare(Box<Expr>, Sign, Box<Expr>),
    /// `a in (...)`, `a : "..."`, `like` and `regex`.
    Among {
        /// What is looked for.
        of: Box<Expr>,
        /// Whether it is `not in`.
        negated: bool,
        /// The operator.
        how: How,
        /// What it is looked for among.
        values: Vec<Expr>,
    },
    /// `null`.
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// A string literal, by its value.
    Text(String),
    /// A number, as written and without a sign.
    Number(String),
    /// A field.
    Field {
        /// Its name, without its backticks and its `?`.
        name: String,
        /// Whether it is optional (`?user.id`).
        optional: bool,
    },
    /// A field Elasticsearch reads no name of: one with an index (`args[0]`), or an empty
    /// quoted name. Its text.
    Unnamed(String),
    /// `-a` or `+a`.
    Signed {
        /// Whether the sign is `-`.
        minus: bool,
        /// What it stands before.
        of: Box<Expr>,
    },
    /// A run of `+` and `-`, or of `*`, `/` and `%`, from the left: the first operand, and
    /// each operator with the operand after it.
    Math(Box<Expr>, Vec<(Calc, Expr)>),
    /// A function call.
    Call {
        /// The function, as the catalogue spells it, or else as written.
        name: String,
        /// Whether it ignores letter case (`endsWith~`).
        folded: bool,
        /// The arguments.
        args: Vec<Expr>,
    },
    /// Lineage (`child of [...]`), which Elasticsearch refuses.
    Lineage {
        /// The word before `of`.
        relation: String,
        /// What is between the brackets.
        of: Option<Box<Events>>,
    },
    /// What no variant has, by its text: a string literal or a form Elasticsearch refuses,
    /// and a whole condition that nests deeper than [`DEEPEST`].
    Other(String),
}

/// An operator of a comparison.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `==`.
    Eq,
    /// `!=`.
    Ne,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// An operator that looks a value up among some.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum How {
    /// `in`.
    In,
    /// `in~`.
    InFold,
    /// `:`.
    Is,
    /// `like`.
    Like,
    /// `like~`.
    LikeFold,
    /// `regex`.
    Regex,
    /// `regex~`.
    RegexFold,
}

/// An operator of arithmetic.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Calc {
    /// `+`.
    Add,
    /// `-`.
    Subtract,
    /// `*`.
    Multiply,
    /// `/`.
    Divide,
    /// `%`.
    Modulo,
}

#[verus_verify]
impl Expr {
    /// The expressions directly in it, in the order of the query.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@.len() == parts_of(*self).len(),
            forall|i: int| 0 <= i < r@.len() ==> *#[trigger] r@[i] == parts_of(*self)[i],
    )]
    pub fn parts(&self) -> Vec<&Self> {
        let mut all = Vec::new();
        match &self.says {
            Says::And(of) | Says::Or(of) | Says::Call { args: of, .. } => push_all(&mut all, of),
            Says::Not(of) | Says::Signed { of, .. } => all.push(&**of),
            Says::Compare(left, _, right) => {
                all.push(&**left);
                all.push(&**right);
            }
            Says::Among { of, values, .. } => {
                all.push(&**of);
                push_all(&mut all, values);
            }
            Says::Math(first, rest) => {
                all.push(&**first);
                let mut n = 0;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n <= rest@.len(),
                        all@.len() == n + 1,
                        *all@[0] == **first,
                        forall|i: int| 0 <= i < n ==> *#[trigger] all@[i + 1] == rest@[i].1,
                    decreases rest@.len() - n,
                ))]
                while n < rest.len() {
                    all.push(&rest[n].1);
                    n += 1;
                }
            }
            Says::Lineage {
                of: Some(events), ..
            } => {
                if let Some(condition) = &events.condition {
                    all.push(condition);
                }
            }
            Says::Lineage { of: None, .. }
            | Says::Null
            | Says::Bool(_)
            | Says::Text(_)
            | Says::Number(_)
            | Says::Field { .. }
            | Says::Unnamed(_)
            | Says::Other(_) => {}
        }
        proof! {
            assert forall|i: int| 0 <= i < all@.len() implies *#[trigger] all@[i] == parts_of(*self)[i] by {
                match &self.says {
                    Says::Among { values, .. } if i > 0 => {
                        assert(*all@[1 + (i - 1)] == values@[i - 1]);
                    },
                    Says::Math(_, rest) if i > 0 => {
                        assert(*all@[(i - 1) + 1] == rest@[i - 1].1);
                    },
                    Says::And(of) | Says::Or(of) | Says::Call { args: of, .. } => {
                        assert(*all@[0 + i] == of@[i]);
                    },
                    _ => {},
                }
            }
        }
        all
    }

    /// Whether two expressions say the same, wherever each is written.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r == same_says(*self, *other),
        decreases self,
    )]
    pub fn same(&self, other: &Self) -> bool {
        if !same_words(&self.says, &other.says) {
            return false;
        }
        let (mine, others) = (self.parts(), other.parts());
        if mine.len() != others.len() {
            return false;
        }
        proof! { lemma_parts_smaller(*self); }
        let mut n = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n <= mine@.len(),
                mine@.len() == others@.len(),
                mine@.len() == parts_of(*self).len(),
                others@.len() == parts_of(*other).len(),
                forall|i: int| 0 <= i < mine@.len() ==> *#[trigger] mine@[i] == parts_of(*self)[i],
                forall|i: int| 0 <= i < others@.len() ==> *#[trigger] others@[i] == parts_of(*other)[i],
                forall|i: int| 0 <= i < parts_of(*self).len() ==> is_smaller_than(#[trigger] parts_of(*self)[i], *self),
                forall|i: int| 0 <= i < n ==> same_says(#[trigger] parts_of(*self)[i], parts_of(*other)[i]),
            decreases mine@.len() - n,
        ))]
        while n < mine.len() {
            proof! {
                assert(*mine@[n as int] == parts_of(*self)[n as int]);
                assert(*others@[n as int] == parts_of(*other)[n as int]);
                assert(is_smaller_than(parts_of(*self)[n as int], *self));
            }
            if !mine[n].same(others[n]) {
                proof! { assert(!same_says(parts_of(*self)[n as int], parts_of(*other)[n as int])); }
                return false;
            }
            n += 1;
        }
        true
    }
}

/// Adds each of some expressions.
#[verus_spec(
    ensures
        final(all)@.len() == old(all)@.len() + of@.len(),
        forall|i: int| 0 <= i < old(all)@.len() ==> #[trigger] final(all)@[i] == old(all)@[i],
        forall|i: int| 0 <= i < of@.len() ==> *#[trigger] final(all)@[old(all)@.len() + i] == of@[i],
)]
fn push_all<'e>(all: &mut Vec<&'e Expr>, of: &'e [Expr]) {
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= of@.len(),
            all@.len() == old(all)@.len() + n,
            forall|i: int| 0 <= i < old(all)@.len() ==> #[trigger] all@[i] == old(all)@[i],
            forall|i: int| 0 <= i < n ==> *#[trigger] all@[old(all)@.len() + i] == of@[i],
        decreases of@.len() - n,
    ))]
    while n < of.len() {
        all.push(&of[n]);
        n += 1;
    }
}

/// Whether two expressions say the same beside their parts.
#[verus_spec(r => ensures r == same_head(*one, *two))]
fn same_words(one: &Says, two: &Says) -> bool {
    match (one, two) {
        (Says::And(_), Says::And(_))
        | (Says::Or(_), Says::Or(_))
        | (Says::Not(_), Says::Not(_))
        | (Says::Null, Says::Null) => true,
        (Says::Compare(_, one, _), Says::Compare(_, two, _)) => same_sign(*one, *two),
        (
            Says::Among {
                negated: not_one,
                how: one,
                ..
            },
            Says::Among {
                negated: not_two,
                how: two,
                ..
            },
        ) => *not_one == *not_two && same_how(*one, *two),
        (Says::Bool(one), Says::Bool(two)) => *one == *two,
        (Says::Text(one), Says::Text(two))
        | (Says::Number(one), Says::Number(two))
        | (Says::Unnamed(one), Says::Unnamed(two))
        | (Says::Other(one), Says::Other(two)) => one == two,
        (
            Says::Field {
                name: one,
                optional: first,
            },
            Says::Field {
                name: two,
                optional: second,
            },
        ) => one == two && *first == *second,
        (Says::Signed { minus: one, .. }, Says::Signed { minus: two, .. }) => *one == *two,
        (Says::Math(_, one), Says::Math(_, two)) => same_operators(one, two),
        (
            Says::Call {
                name: one,
                folded: first,
                ..
            },
            Says::Call {
                name: two,
                folded: second,
                ..
            },
        ) => one == two && *first == *second,
        (
            Says::Lineage {
                relation: one,
                of: first,
            },
            Says::Lineage {
                relation: two,
                of: second,
            },
        ) => one == two && same_category(first, second),
        _ => false,
    }
}

#[verus_spec(r => ensures r == (one == two))]
const fn same_sign(one: Sign, two: Sign) -> bool {
    matches!(
        (one, two),
        (Sign::Eq, Sign::Eq)
            | (Sign::Ne, Sign::Ne)
            | (Sign::Lt, Sign::Lt)
            | (Sign::Le, Sign::Le)
            | (Sign::Gt, Sign::Gt)
            | (Sign::Ge, Sign::Ge)
    )
}

#[verus_spec(r => ensures r == (one == two))]
const fn same_how(one: How, two: How) -> bool {
    matches!(
        (one, two),
        (How::In, How::In)
            | (How::InFold, How::InFold)
            | (How::Is, How::Is)
            | (How::Like, How::Like)
            | (How::LikeFold, How::LikeFold)
            | (How::Regex, How::Regex)
            | (How::RegexFold, How::RegexFold)
    )
}

/// Whether two runs have the same operators in the same order.
#[verus_spec(r =>
    ensures
        r == (one@.len() == two@.len() && forall|i: int| 0 <= i < one@.len() ==> (#[trigger] one@[i]).0 == two@[i].0),
)]
fn same_operators(one: &[(Calc, Expr)], two: &[(Calc, Expr)]) -> bool {
    if one.len() != two.len() {
        return false;
    }
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= one@.len(),
            one@.len() == two@.len(),
            forall|i: int| 0 <= i < n ==> (#[trigger] one@[i]).0 == two@[i].0,
        decreases one@.len() - n,
    ))]
    while n < one.len() {
        let same = matches!(
            (one[n].0, two[n].0),
            (Calc::Add, Calc::Add)
                | (Calc::Subtract, Calc::Subtract)
                | (Calc::Multiply, Calc::Multiply)
                | (Calc::Divide, Calc::Divide)
                | (Calc::Modulo, Calc::Modulo)
        );
        if !same {
            return false;
        }
        n += 1;
    }
    true
}

/// Whether two lineages are of events of one category, or both of none.
#[verus_spec(r => ensures r == (category_of(*one) == category_of(*two)))]
#[expect(clippy::ref_option, reason = "Verus does not take `Option::as_deref`")]
fn same_category(one: &Option<Box<Events>>, two: &Option<Box<Events>>) -> bool {
    match (category(one), category(two)) {
        (Some(one), Some(two)) => one == two,
        (None, None) => true,
        _ => false,
    }
}

/// The name of the category some events are of.
#[verus_spec(r =>
    ensures
        r is Some == category_of(*events) is Some,
        r matches Some(name) ==> category_of(*events) == Some(name@),
)]
#[expect(clippy::ref_option, reason = "Verus does not take `Option::as_deref`")]
fn category(events: &Option<Box<Events>>) -> Option<&str> {
    match events {
        Some(events) => match &events.category {
            Some(category) => Some(category.name.as_str()),
            None => None,
        },
        None => None,
    }
}

verus! {

/// The expressions directly in one, in the order of the query.
pub open spec fn parts_of(of: Expr) -> Seq<Expr> {
    match of.says {
        Says::And(all) | Says::Or(all) | Says::Call { args: all, .. } => all@,
        Says::Not(x) => seq![*x],
        Says::Signed { of: x, .. } => seq![*x],
        Says::Compare(a, _, b) => seq![*a, *b],
        Says::Among { of: x, values, .. } => seq![*x] + values@,
        Says::Math(first, rest) => seq![*first] + rest@.map_values(|next: (Calc, Expr)| next.1),
        Says::Lineage { of: Some(events), .. } => match events.condition {
            Some(condition) => seq![condition],
            None => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

/// Each part is smaller than what it stands in.
pub proof fn lemma_parts_smaller(of: Expr)
    ensures
        forall|i: int|
            0 <= i < parts_of(of).len() ==> is_smaller_than(#[trigger] parts_of(of)[i], of),
{
    assert forall|i: int| 0 <= i < parts_of(of).len() implies is_smaller_than(
        #[trigger] parts_of(of)[i],
        of,
    ) by {
        match of.says {
            Says::And(all) | Says::Or(all) | Says::Call { args: all, .. } => {
                assert(is_smaller_than(all, of));
                assert(is_smaller_than(all@[i], all));
            },
            Says::Among { values, .. } => {
                if i > 0 {
                    assert(is_smaller_than(values, of));
                    assert(is_smaller_than(values@[i - 1], values));
                }
            },
            Says::Math(_, rest) => {
                if i > 0 {
                    assert(is_smaller_than(rest, of));
                    assert(is_smaller_than(rest@[i - 1], rest));
                    assert(is_smaller_than(rest@[i - 1].1, rest@[i - 1]));
                }
            },
            _ => {},
        }
    }
}

/// The category of a lineage's events, where it names one.
pub open spec fn category_of(events: Option<Box<Events>>) -> Option<Seq<char>> {
    match events {
        Some(events) => match events.category {
            Some(category) => Some(category.name@),
            None => None,
        },
        None => None,
    }
}

/// Whether two expressions say the same beside their parts.
pub open spec fn same_head(one: Says, two: Says) -> bool {
    match (one, two) {
        (Says::And(_), Says::And(_)) => true,
        (Says::Or(_), Says::Or(_)) => true,
        (Says::Not(_), Says::Not(_)) => true,
        (Says::Null, Says::Null) => true,
        (Says::Compare(_, a, _), Says::Compare(_, b, _)) => a == b,
        (Says::Among { negated: n, how: a, .. }, Says::Among { negated: m, how: b, .. }) => n == m
            && a == b,
        (Says::Bool(a), Says::Bool(b)) => a == b,
        (Says::Text(a), Says::Text(b)) => a@ == b@,
        (Says::Number(a), Says::Number(b)) => a@ == b@,
        (Says::Unnamed(a), Says::Unnamed(b)) => a@ == b@,
        (Says::Other(a), Says::Other(b)) => a@ == b@,
        (Says::Field { name: a, optional: n }, Says::Field { name: b, optional: m }) => a@ == b@
            && n == m,
        (Says::Signed { minus: a, .. }, Says::Signed { minus: b, .. }) => a == b,
        (Says::Math(_, a), Says::Math(_, b)) => a@.len() == b@.len() && forall|i: int|
            0 <= i < a@.len() ==> (#[trigger] a@[i]).0 == b@[i].0,
        (Says::Call { name: a, folded: n, .. }, Says::Call { name: b, folded: m, .. }) => a@ == b@
            && n == m,
        (Says::Lineage { relation: a, of: n }, Says::Lineage { relation: b, of: m }) => a@ == b@
            && category_of(n) == category_of(m),
        _ => false,
    }
}

/// Whether two expressions say the same, wherever each is written.
pub open spec fn same_says(one: Expr, two: Expr) -> bool
    decreases one,
    via same_says_ends
{
    &&& same_head(one.says, two.says)
    &&& parts_of(one).len() == parts_of(two).len()
    &&& forall|i: int|
        0 <= i < parts_of(one).len() ==> same_says(#[trigger] parts_of(one)[i], parts_of(two)[i])
}

#[via_fn]
proof fn same_says_ends(one: Expr, two: Expr) {
    lemma_parts_smaller(one);
}

/// What says the same as another says it both ways round.
pub proof fn lemma_same_both_ways(one: Expr, two: Expr)
    requires
        same_says(one, two),
    ensures
        same_says(two, one),
    decreases one,
{
    lemma_parts_smaller(one);
    assert forall|i: int| 0 <= i < parts_of(two).len() implies same_says(
        #[trigger] parts_of(two)[i],
        parts_of(one)[i],
    ) by {
        assert(same_says(parts_of(one)[i], parts_of(two)[i]));
        lemma_same_both_ways(parts_of(one)[i], parts_of(two)[i]);
    }
}

/// And it says what a third says that the other says the same as.
pub proof fn lemma_same_further(one: Expr, two: Expr, three: Expr)
    requires
        same_says(one, two),
        same_says(two, three),
    ensures
        same_says(one, three),
    decreases one,
{
    lemma_parts_smaller(one);
    assert forall|i: int| 0 <= i < parts_of(one).len() implies same_says(
        #[trigger] parts_of(one)[i],
        parts_of(three)[i],
    ) by {
        assert(same_says(parts_of(one)[i], parts_of(two)[i]));
        assert(same_says(parts_of(two)[i], parts_of(three)[i]));
        lemma_same_further(parts_of(one)[i], parts_of(two)[i], parts_of(three)[i]);
    }
}

} // verus!
/// Where a query stops to parse, and what the parser says there.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unread {
    /// The place.
    pub at: ByteSpan,
    /// The message.
    pub says: String,
}

/// The query a text is; `None` for a text without one (a comment alone).
///
/// # Errors
///
/// When the text does not parse.
// unproved(library): it reads a `rowan` tree
pub fn read(source: &str) -> Result<Option<Query>, Unread> {
    let parsed = parser::parse(source);
    if let Some(error) = parsed.errors.first() {
        return Err(Unread {
            at: ByteSpan::new(usize::from(error.gap.start()), usize::from(error.gap.end())),
            says: error.message.clone(),
        });
    }
    let root = SyntaxNode::new_root(parsed.green);
    let reader = Reader { source };
    let Some(node) = root.children().find(|n| n.kind() != K::PIPE_STAGE) else {
        return Ok(None);
    };
    let asks = match node.kind() {
        K::EVENT_QUERY => Asks::Events(reader.events(&node)),
        K::SEQUENCE => Asks::Sequence(reader.sequence(&node)),
        K::SAMPLE => Asks::Sample(reader.sample(&node)),
        _ => Asks::Join(reader.text(&node).to_owned()),
    };
    let pipes = root
        .children()
        .filter(|n| n.kind() == K::PIPE_STAGE)
        .map(|n| reader.pipe(&n))
        .collect();
    Ok(Some(Query {
        at: span(&node),
        asks,
        pipes,
    }))
}

/// Where a node is, without the space and comments around it.
fn span(node: &SyntaxNode) -> ByteSpan {
    crate::nav::span(node)
}

/// What parentheses hold.
// unproved(library): it reads a `rowan` tree
fn bare(node: &SyntaxNode) -> SyntaxNode {
    let mut node = node.clone();
    while node.kind() == K::PARENTHESIZED_EXPRESSION {
        match node.children().next() {
            Some(inner) => node = inner,
            None => break,
        }
    }
    node
}

/// Whether a part stands in more than [`DEEPEST`] others. The parentheses around a part
/// are no level, and a chain of one connective is one.
// unproved(library): it reads a `rowan` tree
fn is_deep(node: &SyntaxNode) -> bool {
    // The kinds of the parts around, without parentheses, and whether each is a level.
    let mut around: Vec<(K, bool)> = Vec::new();
    let mut levels = 0;
    for event in node.preorder() {
        match event {
            WalkEvent::Enter(part) => {
                let kind = part.kind();
                let above = around.last().map(|(kind, _)| *kind);
                let (kind, level) = match (kind, above) {
                    (K::PARENTHESIZED_EXPRESSION, above) => (above.unwrap_or(kind), false),
                    (K::AND_EXPRESSION | K::OR_EXPRESSION, Some(above)) if above == kind => {
                        (kind, false)
                    }
                    _ => (kind, true),
                };
                levels += usize::from(level);
                around.push((kind, level));
                if levels > DEEPEST {
                    return true;
                }
            }
            WalkEvent::Leave(_) => {
                if let Some((_, true)) = around.pop() {
                    levels -= 1;
                }
            }
        }
    }
    false
}

/// The first node of a kind in a node.
// unproved(library): it reads a `rowan` tree
fn child(node: &SyntaxNode, kind: K) -> Option<SyntaxNode> {
    node.children().find(|n| n.kind() == kind)
}

/// Whether a node has a token of a kind.
// unproved(library): it reads a `rowan` tree
fn has(node: &SyntaxNode, kind: K) -> bool {
    node.children_with_tokens().any(|c| c.kind() == kind)
}

struct Reader<'s> {
    source: &'s str,
}

impl Reader<'_> {
    // unproved(library): it reads a `rowan` tree
    fn text(&self, node: &SyntaxNode) -> &str {
        let at = span(node);
        self.source.get(at.start..at.end).unwrap_or_default()
    }

    // unproved(library): it reads a `rowan` tree
    fn events(&self, node: &SyntaxNode) -> Events {
        let mut parts = node
            .children()
            .filter(|n| n.kind() != K::MISSING_EVENT_OPEN)
            .peekable();
        let of = parts.next_if(|n| matches!(n.kind(), K::ANY | K::EVENT_CATEGORY));
        let category = of.filter(|n| n.kind() == K::EVENT_CATEGORY).map(|of| {
            let raw = self.text(&of);
            Category {
                at: span(&of),
                name: crate::regex::string_value(raw).unwrap_or_else(|| raw.to_owned()),
            }
        });
        Events {
            at: span(node),
            category,
            condition: parts.next().map(|n| self.whole(&n)),
        }
    }

    // unproved(library): it reads a `rowan` tree
    fn sequence(&self, node: &SyntaxNode) -> Sequence {
        let mut terms: Vec<Term> = node
            .children()
            .filter(|n| n.kind() == K::SEQUENCE_TERM)
            .map(|n| self.term(&n))
            .collect();
        let until = if has(node, K::UNTIL_KW) {
            terms.pop()
        } else {
            None
        };
        Sequence {
            text: self.text(node).to_owned(),
            by: self.keys(node),
            within: child(node, K::SEQUENCE_PARAMS).map(|n| self.length(&n)),
            terms,
            until,
        }
    }

    // unproved(library): it reads a `rowan` tree
    fn sample(&self, node: &SyntaxNode) -> Sample {
        Sample {
            text: self.text(node).to_owned(),
            by: self.keys(node),
            terms: node
                .children()
                .filter(|n| n.kind() == K::JOIN_TERM)
                .map(|n| self.term(&n))
                .collect(),
        }
    }

    /// The time of `with maxspan=`.
    // unproved(library): it reads a `rowan` tree
    fn length(&self, params: &SyntaxNode) -> Length {
        let time = child(params, K::TIME_UNIT);
        let part = |kind| {
            let of = time.as_ref().and_then(|n| child(n, kind));
            of.map(|n| self.text(&n).to_owned())
        };
        Length {
            count: part(K::NUMBER).unwrap_or_default(),
            unit: part(K::IDENTIFIER),
        }
    }

    // unproved(library): it reads a `rowan` tree
    fn term(&self, node: &SyntaxNode) -> Term {
        let option = child(node, K::TERM_OPTION);
        let number = option.and_then(|n| child(&n, K::NUMBER));
        Term {
            at: span(node),
            events: child(node, K::SUBQUERY).map(|n| self.events(&n)),
            by: self.keys(node),
            runs: number.and_then(|n| self.text(&n).parse().ok()),
            missing: node
                .descendants()
                .any(|n| n.kind() == K::MISSING_EVENT_OPEN),
        }
    }

    /// The keys of the `by` of a sequence, a sample or a step.
    // unproved(library): it reads a `rowan` tree
    fn keys(&self, node: &SyntaxNode) -> Vec<Key> {
        let Some(keys) = child(node, K::JOIN_KEYS) else {
            return Vec::new();
        };
        keys.children()
            .map(|key| {
                let of = bare(&key);
                let named = (of.kind() == K::FIELD)
                    .then(|| field(&of, self.source))
                    .flatten();
                Key {
                    at: span(&key),
                    field: named.map(|(name, optional)| FieldName { name, optional }),
                    text: self.text(&key).to_owned(),
                    of: self.whole(&key),
                }
            })
            .collect()
    }

    // unproved(library): it reads a `rowan` tree
    fn pipe(&self, node: &SyntaxNode) -> Pipe {
        let name = child(node, K::IDENTIFIER).map(|n| self.text(&n).to_owned());
        let count = child(node, K::NUMBER).and_then(|n| self.text(&n).parse().ok());
        Pipe {
            at: span(node),
            name: name.unwrap_or_default(),
            count,
            args: node
                .children()
                .skip(1)
                .map(|n| Arg {
                    text: self.text(&n).to_owned(),
                    of: self.whole(&n),
                })
                .collect(),
        }
    }

    /// A condition, a key or an argument; its text alone where it nests too deep.
    // unproved(library): it reads a `rowan` tree
    fn whole(&self, node: &SyntaxNode) -> Expr {
        let node = bare(node);
        if is_deep(&node) {
            return Expr {
                at: span(&node),
                says: Says::Other(self.text(&node).to_owned()),
            };
        }
        self.expr(&node)
    }

    // unproved(library): it reads a `rowan` tree
    fn expr(&self, node: &SyntaxNode) -> Expr {
        let node = bare(node);
        Expr {
            at: span(&node),
            says: self.says(&node),
        }
    }

    // unproved(library): it reads a `rowan` tree
    fn says(&self, node: &SyntaxNode) -> Says {
        let other = || Says::Other(self.text(node).to_owned());
        match node.kind() {
            K::AND_EXPRESSION => Says::And(self.chain(node)),
            K::OR_EXPRESSION => Says::Or(self.chain(node)),
            K::NOT_EXPRESSION => node
                .children()
                .next()
                .map_or_else(other, |of| Says::Not(Box::new(self.expr(&of)))),
            K::COMPARISON => self.comparison(node).unwrap_or_else(other),
            K::PREDICATE_EXPRESSION => self.among(node).unwrap_or_else(other),
            K::NULL => Says::Null,
            K::BOOLEAN => Says::Bool(self.text(node) == "true"),
            K::STRING => crate::regex::string_value(self.text(node)).map_or_else(other, Says::Text),
            K::NUMBER => Says::Number(self.text(node).to_owned()),
            K::FIELD => field(node, self.source).map_or_else(
                || Says::Unnamed(self.text(node).to_owned()),
                |(name, optional)| Says::Field { name, optional },
            ),
            K::UNARY_EXPRESSION => node
                .children()
                .next()
                .map_or_else(other, |of| Says::Signed {
                    minus: has(node, K::MINUS),
                    of: Box::new(self.expr(&of)),
                }),
            K::BINARY_EXPRESSION => self.math(node).unwrap_or_else(other),
            K::FUNCTION_CALL => self.call(node),
            K::RELATIONSHIP => Says::Lineage {
                relation: child(node, K::IDENTIFIER)
                    .map(|n| self.text(&n).to_owned())
                    .unwrap_or_default(),
                of: child(node, K::SUBQUERY).map(|n| Box::new(self.events(&n))),
            },
            _ => other(),
        }
    }

    /// The parts of a chain of one connective, whatever its parentheses.
    // unproved(library): it reads a `rowan` tree
    fn chain(&self, node: &SyntaxNode) -> Vec<Expr> {
        let mut out = Vec::new();
        let mut stack: Vec<SyntaxNode> = node.children().collect();
        stack.reverse();
        while let Some(part) = stack.pop() {
            let part = bare(&part);
            if part.kind() == node.kind() {
                let mut inner: Vec<SyntaxNode> = part.children().collect();
                inner.reverse();
                stack.append(&mut inner);
            } else {
                out.push(self.expr(&part));
            }
        }
        out
    }

    // unproved(library): it reads a `rowan` tree
    fn comparison(&self, node: &SyntaxNode) -> Option<Says> {
        let mut parts = node.children();
        let (left, right) = (parts.next()?, parts.next()?);
        // `==` has no arm: a comparison with no other sign is the one it says.
        let sign = node
            .children_with_tokens()
            .find_map(|c| match c.kind() {
                K::NOT_EQ => Some(Sign::Ne),
                K::LT => Some(Sign::Lt),
                K::LT_EQ => Some(Sign::Le),
                K::GT => Some(Sign::Gt),
                K::GT_EQ => Some(Sign::Ge),
                _ => None,
            })
            .unwrap_or(Sign::Eq);
        let (left, right) = (self.expr(&left), self.expr(&right));
        Some(Says::Compare(Box::new(left), sign, Box::new(right)))
    }

    // unproved(library): it reads a `rowan` tree
    fn among(&self, node: &SyntaxNode) -> Option<Says> {
        let mut parts = node.children();
        let of = self.expr(&parts.next()?);
        let how = node
            .children_with_tokens()
            .find_map(|c| match c.kind() {
                K::IN_KW => Some(How::In),
                K::IN_TILDE => Some(How::InFold),
                K::LIKE_KW => Some(How::Like),
                K::LIKE_TILDE => Some(How::LikeFold),
                K::REGEX_KW => Some(How::Regex),
                K::REGEX_TILDE => Some(How::RegexFold),
                _ => None,
            })
            .unwrap_or(How::Is);
        Some(Says::Among {
            of: Box::new(of),
            negated: has(node, K::NOT_KW),
            how,
            values: parts.map(|n| self.expr(&n)).collect(),
        })
    }

    // unproved(library): it reads a `rowan` tree
    fn math(&self, node: &SyntaxNode) -> Option<Says> {
        let mut first = None;
        let mut rest = Vec::new();
        let mut calc = Calc::Add;
        for part in node.children_with_tokens() {
            match part.kind() {
                K::PLUS => calc = Calc::Add,
                K::MINUS => calc = Calc::Subtract,
                K::STAR => calc = Calc::Multiply,
                K::SLASH => calc = Calc::Divide,
                K::PERCENT => calc = Calc::Modulo,
                _ => {
                    let Some(next) = part.as_node() else { continue };
                    let next = self.expr(next);
                    if first.is_none() {
                        first = Some(next);
                    } else {
                        rest.push((calc, next));
                    }
                }
            }
        }
        Some(Says::Math(Box::new(first?), rest))
    }

    // unproved(library): it reads a `rowan` tree
    fn call(&self, node: &SyntaxNode) -> Says {
        let named = |n: &SyntaxNode| matches!(n.kind(), K::IDENTIFIER | K::CASE_INSENSITIVE_NAME);
        let mut parts = node.children().skip_while(|n| !named(n));
        let name = parts.next();
        let raw = name.as_ref().map(|n| self.text(n)).unwrap_or_default();
        let bare = raw.trim_end_matches('~');
        let known = Catalog::cached().function(bare);
        Says::Call {
            name: known.map_or_else(|| bare.to_owned(), |f| f.name.clone()),
            folded: raw.ends_with('~'),
            args: parts.map(|n| self.expr(&n)).collect(),
        }
    }
}

/// The name of a field, and whether it is an optional one (`?user.id`). `None`
/// where it has an index (`args[0]`), which Elasticsearch refuses.
// unproved(library): it reads a `rowan` tree
fn field(node: &SyntaxNode, source: &str) -> Option<(String, bool)> {
    let mut name = String::new();
    let mut optional = false;
    for part in node.children() {
        match part.kind() {
            K::OPTIONAL_MARKER => optional = true,
            K::IDENTIFIER | K::QUOTED_IDENTIFIER => {
                if !name.is_empty() {
                    name.push('.');
                }
                let text = crate::nav::text(&part, source);
                let bare = text.strip_prefix('`').and_then(|t| t.strip_suffix('`'));
                name.push_str(&bare.map_or_else(|| text.to_owned(), |t| t.replace("``", "`")));
            }
            K::INDEX => return None,
            _ => {}
        }
    }
    (!name.is_empty()).then_some((name, optional))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn at(start: usize, end: usize, says: Says) -> Expr {
        Expr {
            at: ByteSpan::new(start, end),
            says,
        }
    }

    fn named(start: usize, end: usize, name: &str) -> Expr {
        let says = Says::Field {
            name: name.to_owned(),
            optional: false,
        };
        at(start, end, says)
    }

    fn number(start: usize, end: usize, raw: &str) -> Expr {
        at(start, end, Says::Number(raw.to_owned()))
    }

    fn query(source: &str) -> Query {
        read(source).unwrap().unwrap()
    }

    /// The condition of `any where …`, whose places begin at 10.
    fn condition(condition: &str) -> Expr {
        let source = format!("any where {condition}");
        let Asks::Events(events) = query(&source).asks else {
            panic!("{source}");
        };
        events.condition.unwrap()
    }

    fn says(of: &str) -> Says {
        condition(of).says
    }

    #[test]
    fn a_chain_is_one_part_whatever_its_parentheses() {
        let parts = vec![named(11, 12, "a"), named(20, 21, "b"), named(27, 28, "c")];
        assert_eq!(
            condition("(a) and ((b and (c)))"),
            at(10, 31, Says::And(parts))
        );
        let inner = vec![named(18, 19, "b"), named(25, 26, "c")];
        let parts = vec![named(10, 11, "a"), at(17, 26, Says::And(inner))];
        assert_eq!(condition("a or (((b) and c))"), at(10, 28, Says::Or(parts)));
    }

    #[test]
    fn a_negation_has_what_it_negates() {
        let not = Says::Not(Box::new(named(15, 16, "a")));
        assert_eq!(condition("not (a)"), at(10, 17, not));
    }

    #[test]
    fn a_comparison_has_its_two_sides_and_its_sign() {
        for (written, sign) in [
            ("==", Sign::Eq),
            ("!=", Sign::Ne),
            ("<", Sign::Lt),
            ("<=", Sign::Le),
            (">", Sign::Gt),
            (">=", Sign::Ge),
        ] {
            let end = 14 + written.len();
            let says = Says::Compare(
                Box::new(named(10, 11, "a")),
                sign,
                Box::new(number(end - 1, end, "1")),
            );
            assert_eq!(condition(&format!("a {written} 1")), at(10, end, says));
        }
    }

    /// A comparison has one sign, so the one with no arm of its own (`==`) is
    /// what any other comparison reads when the sign is not found.
    #[test]
    fn a_comparison_of_names_and_of_parts_has_its_sign() {
        let equal = Says::Compare(
            Box::new(named(10, 11, "a")),
            Sign::Eq,
            Box::new(named(15, 16, "b")),
        );
        assert_eq!(condition("a == b"), at(10, 16, equal));
        let Says::Compare(_, sign, _) = says("a + 1 != b - 2") else {
            panic!("no comparison")
        };
        assert_eq!(sign, Sign::Ne);
    }

    #[test]
    fn a_lookup_has_its_operator_and_its_values() {
        for (written, how, negated) in [
            ("in", How::In, false),
            ("not in", How::In, true),
            ("in~", How::InFold, false),
            (":", How::Is, false),
            ("like", How::Like, false),
            ("like~", How::LikeFold, false),
            ("regex", How::Regex, false),
            ("regex~", How::RegexFold, false),
        ] {
            let from = 14 + written.len();
            let end = from + 4;
            let value = at(from, from + 3, Says::Text("x".to_owned()));
            let among = Says::Among {
                of: Box::new(named(10, 11, "a")),
                negated,
                how,
                values: vec![value],
            };
            let query = format!("a {written} (\"x\")");
            assert_eq!(condition(&query), at(10, end, among), "{query}");
        }
        let Says::Among { values, .. } = says("a : \"x\"") else {
            panic!("no lookup")
        };
        assert_eq!(values, [at(14, 17, Says::Text("x".to_owned()))]);
    }

    #[test]
    fn a_constant_is_read() {
        assert_eq!(condition("null"), at(10, 14, Says::Null));
        assert_eq!(condition("(true)"), at(11, 15, Says::Bool(true)));
        assert_eq!(says("false"), Says::Bool(false));
        assert_eq!(
            condition(r#""a\tb""#),
            at(10, 16, Says::Text("a\tb".to_owned()))
        );
        assert_eq!(says(r#""""a\t""""#), Says::Text("a\\t".to_owned()));
        assert_eq!(condition("007"), number(10, 13, "007"));
        assert_eq!(condition("1.5e3"), number(10, 15, "1.5e3"));
    }

    #[test]
    fn a_field_has_its_name_without_its_marks() {
        assert_eq!(condition("user.id"), named(10, 17, "user.id"));
        assert_eq!(condition("`a-b`.`c``d`"), named(10, 22, "a-b.c`d"));
        let optional = Says::Field {
            name: "user.id".to_owned(),
            optional: true,
        };
        assert_eq!(condition("?user.id"), at(10, 18, optional));
        let unnamed = Says::Unnamed("args[0]".to_owned());
        assert_eq!(condition("args[0]"), at(10, 17, unnamed));
    }

    #[test]
    fn a_sign_stands_before_what_it_signs() {
        for (written, minus) in [("-(1)", true), ("+(1)", false)] {
            let says = Says::Signed {
                minus,
                of: Box::new(number(12, 13, "1")),
            };
            assert_eq!(condition(written), at(10, 14, says));
        }
    }

    #[test]
    fn a_run_of_arithmetic_is_from_the_left() {
        let run = Says::Math(
            Box::new(named(10, 11, "a")),
            vec![
                (Calc::Add, named(14, 15, "b")),
                (Calc::Subtract, named(18, 19, "c")),
            ],
        );
        assert_eq!(condition("a + b - c"), at(10, 19, run));
        let Says::Math(first, rest) = says("(a * b) / c % d") else {
            panic!("no run")
        };
        assert!(matches!(first.says, Says::Math(..)));
        let calcs: Vec<Calc> = rest.iter().map(|(calc, _)| *calc).collect();
        assert_eq!(calcs, [Calc::Divide, Calc::Modulo]);
    }

    /// Each sign of a run stands for the part after it, even where an earlier
    /// part had another: `a - b + c` is a subtraction and an addition, and
    /// `a / b * c` a division and a multiplication.
    #[test]
    fn each_part_of_a_run_of_arithmetic_has_the_sign_before_it() {
        let run = |first: &str, rest: &[(Calc, &str)]| {
            let rest = rest
                .iter()
                .map(|(calc, name)| (*calc, named(0, 0, name)))
                .collect();
            Says::Math(Box::new(named(0, 0, first)), rest)
        };
        // The places do not matter here, only what each part stands for.
        let strip = |says: Says| {
            let Says::Math(first, rest) = says else {
                panic!("no run")
            };
            let name = |expr: Expr| match expr.says {
                Says::Field { name, .. } => name,
                other => panic!("{other:?}"),
            };
            let rest: Vec<(Calc, String)> = (rest.into_iter())
                .map(|(calc, part)| (calc, name(part)))
                .collect();
            (name(*first), rest)
        };
        for (written, expected) in [
            (
                "a - b + c",
                run("a", &[(Calc::Subtract, "b"), (Calc::Add, "c")]),
            ),
            (
                "a / b * c",
                run("a", &[(Calc::Divide, "b"), (Calc::Multiply, "c")]),
            ),
            (
                "a % b * c / d",
                run(
                    "a",
                    &[
                        (Calc::Modulo, "b"),
                        (Calc::Multiply, "c"),
                        (Calc::Divide, "d"),
                    ],
                ),
            ),
            ("a * b", run("a", &[(Calc::Multiply, "b")])),
            ("a + b", run("a", &[(Calc::Add, "b")])),
        ] {
            let found = strip(says(written));
            let wanted = strip(expected);
            assert_eq!(found, wanted, "{written}");
        }
    }

    #[test]
    fn a_call_names_its_function_as_the_catalogue_does() {
        let call = Says::Call {
            name: "endsWith".to_owned(),
            folded: true,
            args: vec![named(20, 21, "a"), at(23, 26, Says::Text("x".to_owned()))],
        };
        assert_eq!(condition(r#"endsWith~(a, "x")"#), at(10, 27, call));
        let other = Says::Call {
            name: "nope".to_owned(),
            folded: false,
            args: Vec::new(),
        };
        assert_eq!(says("nope()"), other);
    }

    #[test]
    fn a_lineage_keeps_what_is_between_its_brackets() {
        let inside = Events {
            at: ByteSpan::new(19, 32),
            category: None,
            condition: Some(named(30, 31, "a")),
        };
        let lineage = Says::Lineage {
            relation: "child".to_owned(),
            of: Some(Box::new(inside)),
        };
        assert_eq!(condition("child of [any where a]"), at(10, 32, lineage));
    }

    #[test]
    fn a_condition_that_nests_too_deep_is_its_text() {
        let nested = |open: &str, leaf: &str, close: &str, levels: usize| {
            let (open, close) = (open.repeat(levels), close.repeat(levels));
            condition(&format!("{open}{leaf}{close}"))
        };
        // The number is a level too.
        let fits = nested("-(", "1", ")", DEEPEST - 1);
        assert!(matches!(fits.says, Says::Signed { .. }));
        let deep = nested("-(", "1", ")", DEEPEST);
        let text = format!("{}1{}", "-(".repeat(DEEPEST), ")".repeat(DEEPEST));
        assert_eq!(deep, at(10, 10 + text.len(), Says::Other(text)));
        // Neither parentheses nor a longer chain nest.
        assert_eq!(nested("(", "a", ")", 300).says, named(0, 0, "a").says);
        let Says::And(parts) = nested("a and (", "b", ")", 300).says else {
            panic!("no chain")
        };
        assert_eq!(parts.len(), 301);
        assert!(matches!(
            says(&["-(-(a))"; 300].join(" + ")),
            Says::Math(..)
        ));
        let mixed = nested("a and (b or (", "c", "))", DEEPEST / 2);
        assert!(matches!(mixed.says, Says::Other(_)));
    }

    #[test]
    fn a_key_and_an_argument_that_nest_too_deep_are_their_text() {
        let deep = format!("{}a", "- ".repeat(DEEPEST));
        let text = Says::Other(deep.clone());
        let read = query(&format!("sequence by {deep} [a where true] [b where true]"));
        let Asks::Sequence(sequence) = read.asks else {
            panic!("no sequence")
        };
        assert_eq!(sequence.by[0].of.says, text);
        let read = query(&format!("any where true | sort {deep}"));
        assert_eq!(read.pipes[0].args[0].of.says, text);
    }

    #[test]
    fn what_elasticsearch_refuses_is_kept_as_text() {
        assert_eq!(condition("'a'"), at(10, 13, Says::Other("'a'".to_owned())));
    }

    #[test]
    fn an_event_query_has_its_category_and_its_pipes() {
        let source = r#""a b" where true | head 5 | sort (a), b"#;
        let read = query(source);
        assert_eq!(read.at, ByteSpan::new(0, 16));
        let category = Category {
            at: ByteSpan::new(0, 5),
            name: "a b".to_owned(),
        };
        let events = Events {
            at: ByteSpan::new(0, 16),
            category: Some(category),
            condition: Some(at(12, 16, Says::Bool(true))),
        };
        assert_eq!(read.asks, Asks::Events(events));
        let arg = |text: &str, of| Arg {
            text: text.to_owned(),
            of,
        };
        let head = Pipe {
            at: ByteSpan::new(17, 25),
            name: "head".to_owned(),
            count: Some(5),
            args: vec![arg("5", number(24, 25, "5"))],
        };
        let sort = Pipe {
            at: ByteSpan::new(26, 39),
            name: "sort".to_owned(),
            count: None,
            args: vec![arg("(a)", named(34, 35, "a")), arg("b", named(38, 39, "b"))],
        };
        assert_eq!(read.pipes, [head, sort]);
        for no_count in ["(5)", "-5", "99999999999"] {
            let read = query(&format!("any where true | head {no_count}"));
            assert_eq!(read.pipes[0].count, None, "{no_count}");
        }
    }

    #[test]
    fn a_sequence_has_its_keys_time_and_steps() {
        let source = "sequence by a with maxspan=5m [any where true] by (b) with runs=2 \
                      ![x where false] until [any where true]";
        let Asks::Sequence(sequence) = query(source).asks else {
            panic!("no sequence")
        };
        assert_eq!(sequence.text, source);
        let key = Key {
            at: ByteSpan::new(12, 13),
            field: Some(FieldName {
                name: "a".to_owned(),
                optional: false,
            }),
            text: "a".to_owned(),
            of: named(12, 13, "a"),
        };
        assert_eq!(sequence.by, [key]);
        let five = Length {
            count: "5".to_owned(),
            unit: Some("m".to_owned()),
        };
        assert_eq!(sequence.within, Some(five));
        let in_parentheses = Key {
            at: ByteSpan::new(50, 53),
            field: Some(FieldName {
                name: "b".to_owned(),
                optional: false,
            }),
            text: "(b)".to_owned(),
            of: named(51, 52, "b"),
        };
        let first = Term {
            at: ByteSpan::new(30, 65),
            events: Some(Events {
                at: ByteSpan::new(30, 46),
                category: None,
                condition: Some(at(41, 45, Says::Bool(true))),
            }),
            by: vec![in_parentheses],
            runs: Some(2),
            missing: false,
        };
        let x = Category {
            at: ByteSpan::new(68, 69),
            name: "x".to_owned(),
        };
        let second = Term {
            at: ByteSpan::new(66, 82),
            events: Some(Events {
                at: ByteSpan::new(66, 82),
                category: Some(x),
                condition: Some(at(76, 81, Says::Bool(false))),
            }),
            by: Vec::new(),
            runs: None,
            missing: true,
        };
        assert_eq!(sequence.terms, [first, second]);
        let until = sequence.until.unwrap();
        assert_eq!(until.at, ByteSpan::new(89, 105));
        assert!(!until.missing);
    }

    #[test]
    fn a_sample_and_a_join_are_read() {
        let Asks::Sample(sample) = query("sample by ?a [any where true] by b").asks else {
            panic!("no sample")
        };
        let optional = FieldName {
            name: "a".to_owned(),
            optional: true,
        };
        assert_eq!(sample.by[0].field, Some(optional));
        assert_eq!(sample.text, "sample by ?a [any where true] by b");
        assert_eq!(sample.terms.len(), 1);
        assert_eq!(sample.terms[0].at, ByteSpan::new(13, 34));
        assert_eq!(sample.terms[0].by[0].text, "b");
        let source = "join by a [x where true] [y where true]";
        let join = query(&format!("{source} | head 1"));
        assert_eq!(join.asks, Asks::Join(source.to_owned()));
        assert_eq!(join.pipes[0].count, Some(1));
    }

    #[test]
    fn a_text_without_a_query_or_that_does_not_parse() {
        assert_eq!(read("  // nothing"), Ok(None));
        let unread = read("any where").unwrap_err();
        assert_eq!(unread.at, ByteSpan::new(9, 9));
        assert!(!unread.says.is_empty());
    }

    #[test]
    fn two_expressions_say_the_same_wherever_they_stand() {
        for (one, two) in [
            ("a == 1", "((a))==1"),
            ("a in (\"x\")", "a  in  (\"\"\"x\"\"\")"),
            ("f(a, b + 1) and not c", "f(a,(b+1)) and (not (c))"),
            ("child of [x where a]", "child of [ x where (a) ]"),
        ] {
            assert!(condition(one).same(&condition(two)), "{one} {two}");
        }
        for (one, two) in [
            ("a", "?a"),
            ("a", "b"),
            ("a == 1", "a != 1"),
            ("a == 1", "a == 1.0"),
            ("a in (1)", "a not in (1)"),
            ("a in (1)", "a in~ (1)"),
            ("a in (1)", "a in (1, 2)"),
            ("a and b", "a or b"),
            ("a + b", "a - b"),
            ("-a", "+a"),
            ("f(a)", "g(a)"),
            ("f~(a)", "f(a)"),
            ("true", "false"),
            ("1", "\"1\""),
            ("child of [x where a]", "child of [y where a]"),
            ("child of [x where a]", "event of [x where a]"),
        ] {
            assert!(!condition(one).same(&condition(two)), "{one} {two}");
        }
    }
}
