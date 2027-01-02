//! What a query's tree says, for the lowering to the detection MIR (`opentide-lower`): its
//! stages, and the filters and expressions in them, as plain values that a proof can follow.
//!
//! Names, texts and patterns are read once, without their quotes. A number stays as the query
//! writes it, as do the pattern and the flags of a regular expression.

use opentide_core::ByteSpan;
use opentide_parse::ast::AstNode;
use vstd::prelude::*;

use crate::ast;
use crate::catalog::{Catalog, Function};
use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

/// How many stages, filters and expressions may be in each other. What is deeper is `Deep`, so
/// that a reader of the parts may call itself for each one. An expression without parts is read
/// at any depth: the name of a column is always there.
pub const DEEPEST: usize = 64;

/// The stages of a query, of a branch or of a `{ … }`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Pipeline {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// The stages, in their order.
    pub steps: Vec<Step>,
}

/// A stage.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Step {
    /// Where the query writes it, its parentheses too where it is a filter.
    pub at: ByteSpan,
    /// What it does.
    pub is: Stage,
    /// Whether a search that names no field is anywhere in it: free text, or `wildcard()`
    /// without `field`. What the saved searches it calls have is not said here.
    pub searches: bool,
    /// Whether an expression in it may have a named group, which adds a column.
    pub groups: bool,
    /// The saved searches it calls, by where each call starts.
    pub calls: Vec<usize>,
}

/// What a stage does.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Stage {
    /// A filter.
    Filter(Filter),
    /// `f()`.
    Call(Call),
    /// `!f()`: the call, which says that it is negated.
    Not(Call),
    /// `field =~ f()`, `field =~ !f()`.
    Into(Arg, Called),
    /// `[f(), g()]`.
    Stats(Vec<Arg>),
    /// `case { … ; … }`: the branches.
    Case(Vec<Pipeline>),
    /// `field match { … => … ; … }`.
    Match(Arg, Vec<Matched>),
    /// `field := value`.
    Assign(Assignment),
    /// `$name(…)`: the text it stands for is found by where the call starts.
    Saved,
    /// `field <=> other`: the two names.
    Link(String, String),
    /// A stage that is in [`DEEPEST`] other parts.
    Deep,
    /// A stage that lacks a part, which no query that parses has.
    Broken,
}

/// What stands behind `=~` or in the guard of a branch.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Called {
    /// `f()`.
    Plain(Call),
    /// `!f()`, and where the `!` begins it.
    Not(ByteSpan, Call),
    /// No call, which no query that parses has.
    Broken,
}

/// A branch of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Matched {
    /// Where the guard is.
    pub at: ByteSpan,
    /// Which values take it.
    pub guard: Guard,
    /// Its stages.
    pub body: Pipeline,
}

/// Which values take a branch of `match`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Guard {
    /// `*`, `true` or `false`: every value that is left, also none.
    Rest,
    /// A pattern, without its quotes.
    Pattern(String),
    /// A regular expression.
    Regex(Regex),
    /// A function.
    Call(Called),
    /// `?name`.
    Parameter(Parameter),
    /// None, which no query that parses has.
    Broken,
}

/// `field := value`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Assignment {
    /// The field: a [`Expr`] that is a name or a text.
    pub field: Box<Arg>,
    /// Its value.
    pub value: Box<Expr>,
}

/// A filter, and where it is: without the parentheses around it.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Filter {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it asks.
    pub is: Asks,
}

/// What a filter asks.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Asks {
    /// `a and b`, `a b`: one list for a chain, whatever its parentheses. None of its parts is
    /// an `And`.
    And(Vec<Filter>),
    /// `a or b`, the same.
    Or(Vec<Filter>),
    /// `not a`, `!a`.
    Not(Box<Filter>),
    /// `field = value`.
    Field(Compared),
    /// A search that names no field.
    Free(Operand),
    /// `true`, `false`.
    Bool(bool),
    /// A filter that is in [`DEEPEST`] other parts.
    Deep,
    /// A filter that lacks a part, which no query that parses has.
    Broken,
}

/// `field = value`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Compared {
    /// The field, which a query that parses always has: the grammar takes no regular
    /// expression or parameter in its place.
    pub field: Option<String>,
    /// Where the field is.
    pub field_at: ByteSpan,
    /// How it is compared.
    pub sign: Sign,
    /// The value.
    pub value: Operand,
    /// Where the value is.
    pub value_at: ByteSpan,
}

/// How a filter compares.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    /// `=`.
    Eq,
    /// `!=`.
    Ne,
    /// `like`.
    Like,
    /// `<`.
    Lt,
    /// `<=`.
    Le,
    /// `>`.
    Gt,
    /// `>=`.
    Ge,
}

/// The value of a filter.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Operand {
    /// A pattern, without its quotes.
    Text(String),
    /// `/pattern/flags`.
    Regex(Regex),
    /// `?name`.
    Parameter(Parameter),
}

/// `/pattern/flags`, both as the query writes them.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Regex {
    /// What is between the slashes.
    pub pattern: String,
    /// What follows them.
    pub flags: String,
}

/// `?name`, `?{name=default}`.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Parameter {
    /// The name, without its quotes.
    pub name: String,
    /// Its default, without its quotes.
    pub default: Option<String>,
}

/// An expression, and where it is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Expr {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it is.
    pub is: Kind,
}

/// What an expression is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Kind {
    /// `"a"`: without its quotes.
    Text(String),
    /// `5`, `1.5`: as the query writes it.
    Number(String),
    /// `true`, `false`: which, and as the query writes it.
    Bool(bool, String),
    /// A field, or a pattern that stands in the place of one.
    Name(String),
    /// `(a)`.
    Paren(Box<Arg>),
    /// `-5`: a number with its sign, as the query writes it.
    Signed(String),
    /// `-a`.
    Minus(Box<Expr>),
    /// `!a`.
    Not(Box<Expr>),
    /// `a + b - c`: the parts, and the operators between them.
    Binary(Vec<Expr>, Vec<Operator>),
    /// A call.
    Call(Call),
    /// `?name`.
    Parameter(Parameter),
    /// `[a, b]`.
    Array(Vec<Arg>),
    /// `{ … }`; none for `{}`.
    Subquery(Option<Pipeline>),
    /// `name: { … }`.
    Named(String, Option<Pipeline>),
    /// An expression that is in [`DEEPEST`] other parts.
    Deep,
    /// An expression that lacks a part, which no query that parses has.
    Broken,
}

/// An operator of an expression.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Operator {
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
    /// `<=>`.
    Link,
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

/// A value given to a parameter, or an element of an array.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Arg {
    /// Where the query writes it.
    pub at: ByteSpan,
    /// What it is.
    pub is: Given,
}

/// What a value is.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub enum Given {
    /// An expression.
    Expr(Expr),
    /// A bare word behind `name=`: as the query writes it, and without its quotes.
    Word(String, String),
    /// `{ … } include: [a, b]`: the expression, and each attribute with its name as written.
    With(Expr, Vec<(String, Expr)>),
    /// `field := value`.
    Assign(Assignment),
}

/// A call, with what the catalogue says of its function.
#[verus_verify]
#[cfg_attr(verus_keep_ghost, verifier::external_derive)]
#[derive(Debug, Clone, PartialEq)]
pub struct Call {
    /// Where the query writes it, without a `!`.
    pub at: ByteSpan,
    /// The catalogue's name, or the one written.
    pub name: String,
    /// Whether the catalogue has the function.
    pub known: bool,
    /// Each value with the name of its parameter: the catalogue's, or the one written.
    pub args: Vec<(String, Arg)>,
    /// Whether an argument fits no parameter of the catalogue's.
    pub stray: bool,
    /// Whether a `!` stands before it.
    pub negated: bool,
}

impl Sign {
    /// As the query writes it, `like` in lower case.
    // unproved(pending #5245)
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "=",
            Self::Ne => "!=",
            Self::Like => "like",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
        }
    }

    // unproved(pending #5245)
    fn of(written: &str) -> Option<Self> {
        [
            Self::Eq,
            Self::Ne,
            Self::Like,
            Self::Lt,
            Self::Le,
            Self::Gt,
            Self::Ge,
        ]
        .into_iter()
        .find(|sign| sign.as_str().eq_ignore_ascii_case(written))
    }
}

impl Operator {
    /// As the query writes it.
    // unproved(pending #5245)
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::Link => "<=>",
            Self::Add => "+",
            Self::Subtract => "-",
            Self::Multiply => "*",
            Self::Divide => "/",
            Self::Modulo => "%",
        }
    }

    // unproved(pending #5245)
    fn of(written: &str) -> Option<Self> {
        [
            Self::Eq,
            Self::Ne,
            Self::Lt,
            Self::Le,
            Self::Gt,
            Self::Ge,
            Self::Link,
            Self::Add,
            Self::Subtract,
            Self::Multiply,
            Self::Divide,
            Self::Modulo,
        ]
        .into_iter()
        .find(|operator| operator.as_str() == written)
    }
}

verus! {

/// The text of a literal or a bare name: the kinds that have one.
pub open spec fn written(kind: Kind) -> Option<Seq<char>> {
    match kind {
        Kind::Text(s)
        | Kind::Number(s)
        | Kind::Bool(_, s)
        | Kind::Name(s)
        | Kind::Signed(s) => Some(s@),
        _ => None,
    }
}

/// The same of an argument.
pub open spec fn arg_written(arg: Arg) -> Option<Seq<char>> {
    match arg.is {
        Given::Expr(x) => written(x.is),
        Given::Word(_, s) => Some(s@),
        _ => None,
    }
}

/// The first argument of a parameter.
pub open spec fn first_named(args: Seq<(String, Arg)>, name: Seq<char>) -> Option<Arg>
    decreases args.len(),
{
    if args.len() == 0 {
        None
    } else if args[0].0@ == name {
        Some(args[0].1)
    } else {
        first_named(args.skip(1), name)
    }
}

/// The elements of an array, or the argument itself.
pub open spec fn items(arg: Arg) -> Seq<Arg> {
    match arg.is {
        Given::Expr(x) => match x.is {
            Kind::Array(of) => of@,
            _ => seq![arg],
        },
        _ => seq![arg],
    }
}

/// The items of every argument of a parameter, in the order written.
pub open spec fn all_named(args: Seq<(String, Arg)>, name: Seq<char>) -> Seq<Arg>
    decreases args.len(),
{
    if args.len() == 0 {
        Seq::empty()
    } else {
        all_named(args.drop_last(), name) + if args.last().0@ == name {
            items(args.last().1)
        } else {
            Seq::empty()
        }
    }
}

/// Whether each argument has one of these names, and none twice.
pub open spec fn each_once(args: Seq<(String, Arg)>, names: Seq<&str>) -> bool {
    forall|i: int|
        0 <= i < args.len() ==> (exists|k: int|
            0 <= k < names.len() && (#[trigger] names[k])@ == (#[trigger] args[i]).0@) && (forall|
            j: int,
        |
            0 <= j < i ==> (#[trigger] args[j]).0@ != args[i].0@)
}

/// Whether the argument at a place has none of these names, or one that an argument
/// before it has.
pub open spec fn misfits(args: Seq<(String, Arg)>, names: Seq<&str>, i: int) -> bool {
    &&& 0 <= i < args.len()
    &&& (forall|k: int| 0 <= k < names.len() ==> (#[trigger] names[k])@ != args[i].0@) || (exists|
        j: int,
    |
        0 <= j < i && (#[trigger] args[j]).0@ == args[i].0@)
}

/// What a `true` or `false` parameter says: only the two words as written.
pub open spec fn flagged(args: Seq<(String, Arg)>, name: Seq<char>, left_out: bool) -> Option<
    bool,
> {
    match first_named(args, name) {
        None => Some(left_out),
        Some(arg) => if arg_written(arg) == Some("true"@) {
            Some(true)
        } else if arg_written(arg) == Some("false"@) {
            Some(false)
        } else {
            None
        },
    }
}

} // verus!

/// Whether a text is one that an argument or a parameter wrote.
#[verus_spec(r => ensures r == (of@ == word@))]
fn same(of: &str, word: &str) -> bool {
    of == word
}

#[verus_verify]
impl Expr {
    /// The text of a literal or a bare name.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some <==> written(self.is) is Some,
            r matches Some(s) ==> written(self.is) == Some(s@),
    )]
    pub fn literal(&self) -> Option<String> {
        match &self.is {
            Kind::Text(of)
            | Kind::Number(of)
            | Kind::Bool(_, of)
            | Kind::Name(of)
            | Kind::Signed(of) => Some(of.clone()),
            _ => None,
        }
    }
}

impl Arg {
    /// An expression as a value.
    #[must_use]
    pub fn of(expr: Expr) -> Self {
        Self {
            at: expr.at,
            is: Given::Expr(expr),
        }
    }

    /// The expression it is, where it is one.
    // unproved(pending #5245)
    #[must_use]
    pub fn expr(&self) -> Option<&Expr> {
        match &self.is {
            Given::Expr(expr) => Some(expr),
            _ => None,
        }
    }

    /// [`Self::parts`], as copies.
    // unproved(pending #5245)
    #[must_use]
    pub fn elements(&self) -> Vec<Arg> {
        self.parts().into_iter().cloned().collect()
    }
}

#[verus_verify]
impl Arg {
    /// The text of a literal or a bare name.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some <==> arg_written(*self) is Some,
            r matches Some(s) ==> arg_written(*self) == Some(s@),
    )]
    pub fn literal(&self) -> Option<String> {
        match &self.is {
            Given::Expr(expr) => expr.literal(),
            Given::Word(_, word) => Some(word.clone()),
            Given::With(..) | Given::Assign(_) => None,
        }
    }

    /// The elements of an array, or the value itself, where they stand.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@.map_values(|a: &Arg| *a) == items(*self),
    )]
    pub fn parts(&self) -> Vec<&Arg> {
        let mut found = Vec::new();
        self.push_elements(&mut found);
        proof! {
            assert(found@.map_values(|a: &Arg| *a) =~= items(*self));
        }
        found
    }

    /// Puts its elements behind those found.
    #[verus_spec(
        ensures
            final(found)@.map_values(|a: &Arg| *a) == old(found)@.map_values(|a: &Arg| *a) + items(*self),
    )]
    fn push_elements<'a>(&'a self, found: &mut Vec<&'a Arg>) {
        proof_decl! { let ghost before = found@.map_values(|a: &Arg| *a); }
        let array = match &self.is {
            Given::Expr(expr) => match &expr.is {
                Kind::Array(of) => Some(of),
                _ => None,
            },
            _ => None,
        };
        if let Some(of) = array {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    i <= of@.len(),
                    found@.map_values(|a: &Arg| *a) == before + of@.take(i as int),
                decreases of@.len() - i,
            ))]
            while i < of.len() {
                proof_decl! { let ghost was = found@; }
                found.push(&of[i]);
                proof! {
                    assert(found@.map_values(|a: &Arg| *a) =~= was.map_values(|a: &Arg| *a).push(of@[i as int]));
                    assert(of@.take(i + 1) =~= of@.take(i as int).push(of@[i as int]));
                }
                i += 1;
            }
            proof! { assert(of@.take(i as int) =~= of@); }
        } else {
            found.push(self);
            proof! {
                assert(found@.map_values(|a: &Arg| *a) =~= before + seq![*self]);
            }
        }
    }
}

impl Call {
    /// A function named without its parentheses, as `function=count` is.
    // unproved(pending #5245)
    #[must_use]
    pub fn bare(name: &str, at: ByteSpan) -> Self {
        let function = Catalog::cached().function(name);
        Self {
            at,
            name: function.map_or_else(|| name.to_owned(), |f| f.name.clone()),
            known: function.is_some(),
            args: Vec::new(),
            stray: false,
            negated: false,
        }
    }

    /// What the catalogue says of the function, where it has it.
    // unproved(pending #5245)
    #[must_use]
    pub fn function(&self) -> Option<&'static Function> {
        if self.known {
            Catalog::cached().function(&self.name)
        } else {
            None
        }
    }

    /// An argument without a name.
    // unproved(pending #5245)
    pub fn unnamed(&mut self, value: Arg) {
        let parameter = self.function().and_then(Function::unnamed_parameter);
        self.stray |= parameter.is_none();
        let name = parameter.map(|p| p.name.clone()).unwrap_or_default();
        self.args.push((name, value));
    }

    /// [`Self::every`], as copies.
    // unproved(pending #5245)
    #[must_use]
    pub fn all(&self, name: &str) -> Vec<Arg> {
        self.every(name).into_iter().cloned().collect()
    }

    /// The column the result goes to: `as`, or the catalogue's default.
    // unproved(pending #5245)
    #[must_use]
    pub fn output(&self) -> Option<String> {
        if self.get("as").is_some() {
            return self.literal("as").filter(|name| !name.is_empty());
        }
        let function = self.function()?;
        function
            .parameters
            .iter()
            .find(|p| p.name == "as")
            .and_then(|p| p.default.clone())
    }
}

#[verus_verify]
impl Call {
    /// The first value of a parameter.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r is Some <==> first_named(self.args@, name@) is Some,
            r matches Some(a) ==> first_named(self.args@, name@) == Some(*a),
    )]
    pub fn get(&self, name: &str) -> Option<&Arg> {
        let mut i = 0;
        proof! { assert(self.args@.skip(0) =~= self.args@); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.args@.len(),
                first_named(self.args@, name@) == first_named(self.args@.skip(i as int), name@),
            decreases self.args@.len() - i,
        ))]
        while i < self.args.len() {
            proof! { assert(self.args@.skip(i as int).skip(1) =~= self.args@.skip(i + 1)); }
            if same(self.args[i].0.as_str(), name) {
                return Some(&self.args[i].1);
            }
            i += 1;
        }
        None
    }

    /// Every value of a parameter, an array being its elements, where they stand.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r@.map_values(|a: &Arg| *a) == all_named(self.args@, name@),
    )]
    pub fn every(&self, name: &str) -> Vec<&Arg> {
        let mut found = Vec::new();
        let mut i = 0;
        proof! { assert(found@.map_values(|a: &Arg| *a) =~= all_named(self.args@.take(0), name@)); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.args@.len(),
                found@.map_values(|a: &Arg| *a) == all_named(self.args@.take(i as int), name@),
            decreases self.args@.len() - i,
        ))]
        while i < self.args.len() {
            proof! { assert(self.args@.take(i + 1).drop_last() =~= self.args@.take(i as int)); }
            if same(self.args[i].0.as_str(), name) {
                self.args[i].1.push_elements(&mut found);
            }
            proof! {
                if self.args@[i as int].0@ != name@ {
                    assert(found@.map_values(|a: &Arg| *a) + Seq::<Arg>::empty() =~= found@.map_values(|a: &Arg| *a));
                }
            }
            i += 1;
        }
        proof! { assert(self.args@.take(i as int) =~= self.args@); }
        found
    }

    /// Whether only these parameters are given, each once.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r == (!self.stray && each_once(self.args@, names@)),
            !r && !self.stray ==> exists|i: int| #[trigger] misfits(self.args@, names@, i),
    )]
    pub fn only(&self, names: &[&str]) -> bool {
        if self.stray {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= self.args@.len(),
                each_once(self.args@.take(i as int), names@),
            decreases self.args@.len() - i,
        ))]
        while i < self.args.len() {
            let name = self.args[i].0.as_str();
            let mut known = false;
            let mut k = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    k <= names@.len(),
                    known == exists|n: int| 0 <= n < k && (#[trigger] names@[n])@ == name@,
                decreases names@.len() - k,
            ))]
            while k < names.len() {
                if same(names[k], name) {
                    known = true;
                }
                k += 1;
            }
            if !known {
                proof! {
                    assert(!each_once(self.args@, names@)) by {
                        assert(self.args@[i as int].0@ == name@);
                    }
                    assert(misfits(self.args@, names@, i as int));
                }
                return false;
            }
            let mut j = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    j <= i < self.args@.len(),
                    name@ == self.args@[i as int].0@,
                    forall|n: int| 0 <= n < j ==> (#[trigger] self.args@[n]).0@ != name@,
                decreases i - j,
            ))]
            while j < i {
                if same(self.args[j].0.as_str(), name) {
                    proof! {
                        assert(!each_once(self.args@, names@)) by {
                            assert(self.args@[i as int].0@ == name@);
                            assert(self.args@[j as int].0@ == name@);
                        }
                        assert(misfits(self.args@, names@, i as int));
                    }
                    return false;
                }
                j += 1;
            }
            proof! {
                let done = self.args@.take(i + 1);
                assert forall|n: int| 0 <= n < done.len() implies
                    (exists|k: int| 0 <= k < names@.len() && (#[trigger] names@[k])@ == (#[trigger] done[n]).0@)
                        && (forall|m: int| 0 <= m < n ==> (#[trigger] done[m]).0@ != done[n].0@) by {
                    if n < i {
                        assert(done[n] == self.args@.take(i as int)[n]);
                        assert forall|m: int| 0 <= m < n implies (#[trigger] done[m]).0@ != done[n].0@ by {
                            assert(done[m] == self.args@.take(i as int)[m]);
                        }
                    }
                }
            }
            i += 1;
        }
        proof! { assert(self.args@.take(i as int) =~= self.args@); }
        true
    }

    /// The literal given to a parameter; `None` also where it is not one.
    #[must_use]
    #[verus_spec(r =>
        ensures
            r matches Some(s) ==> first_named(self.args@, name@) matches Some(a) && arg_written(a) == Some(s@),
            r is None ==> (first_named(self.args@, name@) matches Some(a) ==> arg_written(a) is None),
    )]
    pub fn literal(&self, name: &str) -> Option<String> {
        match self.get(name) {
            Some(a) => a.literal(),
            None => None,
        }
    }

    /// A `true` or `false` parameter; `None` where something else is written.
    #[must_use]
    #[verus_spec(r => ensures r == flagged(self.args@, name@, default))]
    pub fn flag(&self, name: &str, default: bool) -> Option<bool> {
        let Some(a) = self.get(name) else {
            return Some(default);
        };
        let word = a.literal()?;
        if same(word.as_str(), "true") {
            Some(true)
        } else if same(word.as_str(), "false") {
            Some(false)
        } else {
            None
        }
    }
}

/// Where a node is, without the space and comments around it.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn span(node: &SyntaxNode) -> ByteSpan {
    let range = node.text_range();
    let inside = |token: &SyntaxToken| range.contains_range(token.text_range());
    let first = std::iter::successors(node.first_token(), SyntaxToken::next_token)
        .take_while(inside)
        .find(|t| !is_trivia(t.kind()));
    let last = std::iter::successors(node.last_token(), SyntaxToken::prev_token)
        .take_while(inside)
        .find(|t| !is_trivia(t.kind()));
    match (first, last) {
        (Some(first), Some(last)) => ByteSpan::new(
            usize::from(first.text_range().start()),
            usize::from(last.text_range().end()),
        ),
        _ => ByteSpan::new(usize::from(range.start()), usize::from(range.end())),
    }
}

// unproved(pending #5245)
fn is_trivia(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::WHITESPACE | SyntaxKind::LINE_COMMENT | SyntaxKind::BLOCK_COMMENT
    )
}

/// The text of a node without the space and comments around it.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn text<'q>(query: &'q str, node: &SyntaxNode) -> &'q str {
    let at = span(node);
    query.get(at.start..at.end).unwrap_or_default()
}

/// A quoted string's value: `\"`, `\\`, `\n`, `\t`, `\uXXXX`, `\xHH` and a
/// backslash at the end of a line are read; any other backslash stays with what
/// follows it, which a regular expression needs. A text without quotes stays.
// unproved(pending #5245)
#[must_use]
pub fn unquote(of: &str) -> String {
    let Some(inner) = of.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
        return of.to_owned();
    };
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('"') => out.push('"'),
            Some('\\') => out.push('\\'),
            Some('n') => out.push('\n'),
            Some('t') => out.push('\t'),
            Some(kind @ ('u' | 'x')) => {
                let width = if kind == 'u' { 4 } else { 2 };
                let digits: String = chars.clone().take(width).collect();
                let read = (digits.len() == width)
                    .then(|| u32::from_str_radix(&digits, 16).ok())
                    .flatten()
                    .and_then(char::from_u32);
                if let Some(read) = read {
                    out.push(read);
                    chars.by_ref().take(width).for_each(drop);
                } else {
                    out.push('\\');
                    out.push(kind);
                }
            }
            Some('\n' | '\r') => {}
            Some(other) => {
                out.push('\\');
                out.push(other);
            }
            None => out.push('\\'),
        }
    }
    out
}

/// The name a field is written with.
#[must_use]
pub fn field_name(query: &str, node: &SyntaxNode) -> String {
    unquote(text(query, node))
}

/// Whether a text reads as a number: a sign, digits with a point at most, and
/// an exponent.
// unproved(pending #5245)
#[must_use]
pub fn is_number(of: &str) -> bool {
    let rest = of.strip_prefix(['+', '-']).unwrap_or(of);
    let (mantissa, exponent) = match rest.split_once(['e', 'E']) {
        Some((m, e)) => (m, Some(e.strip_prefix(['+', '-']).unwrap_or(e))),
        None => (rest, None),
    };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let whole = match mantissa.split_once('.') {
        Some((a, b)) => digits(a) && digits(b),
        None => digits(mantissa),
    };
    whole && exponent.is_none_or(digits)
}

/// A filter without the parentheses around it.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn unparen(mut filter: ast::Filter) -> ast::Filter {
    while let ast::Filter::ParenthesizedFilter(around) = &filter {
        let Some(inner) = around.filter() else { break };
        filter = inner;
    }
    filter
}

/// The parts of a chain of one connective, whatever its parentheses.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn flatten(chain: &ast::Filter) -> Vec<ast::Filter> {
    let same = chain.syntax().kind();
    let mut out = Vec::new();
    let mut todo = vec![chain.clone()];
    while let Some(next) = todo.pop() {
        let next = unparen(next);
        let children: Option<Vec<ast::Filter>> = match &next {
            ast::Filter::AndFilter(and) if same == SyntaxKind::AND_FILTER => {
                Some(and.filters().collect())
            }
            ast::Filter::OrFilter(or) if same == SyntaxKind::OR_FILTER => {
                Some(or.filters().collect())
            }
            _ => None,
        };
        match children {
            Some(children) => todo.extend(children.into_iter().rev()),
            None => out.push(next),
        }
    }
    out
}

/// The stages of a text that is parsed already: `tree` is the root of the
/// parse of `text`, which has no error.
// unproved(library): it reads a rowan tree
#[must_use]
pub fn pipeline(text: &str, tree: &SyntaxNode) -> Option<Pipeline> {
    let of = ast::SourceFile::cast(tree.clone())?.pipeline()?;
    Some(Reader { text, depth: 0 }.pipeline(&of))
}

/// Whether an expression can have others in it.
// unproved(library): it asks a rowan node for its kind
fn has_parts(of: &ast::Expr) -> bool {
    match of {
        ast::Expr::String(_)
        | ast::Expr::Number(_)
        | ast::Expr::Boolean(_)
        | ast::Expr::FieldName(_)
        | ast::Expr::Tag(_)
        | ast::Expr::UnquotedPattern(_)
        | ast::Expr::QueryParameter(_) => false,
        ast::Expr::ParenthesizedExpression(_)
        | ast::Expr::UnaryExpression(_)
        | ast::Expr::BinaryExpression(_)
        | ast::Expr::FunctionCall(_)
        | ast::Expr::Array(_)
        | ast::Expr::Subquery(_)
        | ast::Expr::NamedSubquery(_) => true,
    }
}

/// The name of the parameter that an argument of a call gives its value, and
/// the node of that value. With it, whether the argument fits no parameter.
// unproved(library): it reads a rowan tree
fn argued(
    text_of: &str,
    function: Option<&Function>,
    argument: &ast::CallArgument,
) -> (Option<(String, SyntaxNode)>, bool) {
    match argument {
        ast::CallArgument::Argument(one) => {
            let Some(value) = one.value() else {
                return (None, false);
            };
            let parameter = function.and_then(Function::unnamed_parameter);
            let name = parameter.map(|p| p.name.clone()).unwrap_or_default();
            (Some((name, value.syntax().clone())), parameter.is_none())
        }
        ast::CallArgument::NamedArgument(one) => {
            let name = one
                .name()
                .map(|n| unquote(text(text_of, n.syntax())))
                .unwrap_or_default();
            // `table` is another name of `file`, for a table the query
            // defines.
            let name = if name == "table" { "file" } else { &name };
            let parameter = function.and_then(|f| {
                f.parameters
                    .iter()
                    .find(|p| p.answers_to(name))
                    .map(|p| p.name.clone())
            });
            let stray = parameter.is_none();
            let name = parameter.unwrap_or_else(|| name.to_owned());
            let value = one.value().map(|v| (name, v.syntax().clone()));
            (value, stray)
        }
    }
}

/// Whether a call is `wildcard()` without a `field`.
// unproved(library): it reads a rowan tree
fn wildcard_of_the_event(text_of: &str, call: &ast::FunctionCall) -> bool {
    let written = call.name().map_or("", |n| text(text_of, n.syntax()));
    let Some(function) = Catalog::cached()
        .function(written)
        .filter(|f| f.name == "wildcard")
    else {
        return false;
    };
    !call.arguments().is_some_and(|list| {
        list.call_arguments().any(|argument| {
            argued(text_of, Some(function), &argument)
                .0
                .is_some_and(|(name, _)| name == "field")
        })
    })
}

/// What is found by walking all of a stage: whether a search that names no
/// field is in it, and where the saved searches it calls start.
// unproved(library): it reads a rowan tree
fn walked(text_of: &str, step: &SyntaxNode) -> (bool, Vec<usize>) {
    let mut searches = false;
    let mut calls = Vec::new();
    for node in step.descendants() {
        match node.kind() {
            SyntaxKind::FREE_TEXT => searches = true,
            SyntaxKind::FUNCTION_CALL => {
                searches = searches
                    || ast::FunctionCall::cast(node)
                        .is_some_and(|c| wildcard_of_the_event(text_of, &c));
            }
            SyntaxKind::SAVED_QUERY => calls.push(span(&node).start),
            _ => {}
        }
    }
    (searches, calls)
}

/// A text being read, and how many stages, filters and expressions the part
/// at hand is in.
struct Reader<'t> {
    text: &'t str,
    depth: usize,
}

// Loops and not iterator adapters below: a debug build has a frame for each
// adapter, and a deep query has these functions many times on the stack.
impl Reader<'_> {
    fn written(&self, node: &SyntaxNode) -> &str {
        text(self.text, node)
    }

    fn unquoted(&self, node: &SyntaxNode) -> String {
        field_name(self.text, node)
    }

    // unproved(library): it reads a rowan tree
    fn pipeline(&mut self, of: &ast::Pipeline) -> Pipeline {
        let mut steps = Vec::new();
        for step in of.steps() {
            steps.push(self.step(&step));
        }
        Pipeline {
            at: span(of.syntax()),
            steps,
        }
    }

    // unproved(library): it reads a rowan tree
    fn step(&mut self, of: &ast::Step) -> Step {
        let node = of.syntax();
        let (searches, calls) = walked(self.text, node);
        let range = std::ops::Range::<usize>::from(node.text_range());
        let whole = self.text.get(range).unwrap_or_default();
        let groups = whole.contains("(?<") || whole.contains("(?P<");
        let is = if self.depth >= DEEPEST {
            Stage::Deep
        } else {
            self.depth += 1;
            let is = self.stage(of);
            self.depth -= 1;
            is
        };
        Step {
            at: span(node),
            is,
            searches,
            groups,
            calls,
        }
    }

    // unproved(library): it reads a rowan tree
    fn stage(&mut self, of: &ast::Step) -> Stage {
        match of {
            ast::Step::Filter(filter) => Stage::Filter(self.filter(filter)),
            ast::Step::FunctionCall(call) => Stage::Call(self.call(call)),
            ast::Step::NegatedFunctionCall(negated) => match self.negated(negated) {
                Called::Not(_, call) => Stage::Not(call),
                _ => Stage::Broken,
            },
            ast::Step::FieldShorthand(of) => match (of.field(), of.function()) {
                (Some(field), Some(function)) => {
                    Stage::Into(self.arg(field.syntax()), self.called(&function))
                }
                _ => Stage::Broken,
            },
            ast::Step::StatsShorthand(of) => {
                let mut elements = Vec::new();
                for element in of.array_elements() {
                    elements.push(self.element(&element));
                }
                Stage::Stats(elements)
            }
            ast::Step::CaseStatement(of) => {
                let mut branches = Vec::new();
                for branch in of.case_branches() {
                    let pipeline = branch.pipeline();
                    branches.push(self.body(pipeline.as_ref(), branch.syntax()));
                }
                Stage::Case(branches)
            }
            ast::Step::MatchStatement(of) => self.matching(of),
            ast::Step::Assignment(of) => self.assignment(of).map_or(Stage::Broken, Stage::Assign),
            ast::Step::SavedQuery(_) => Stage::Saved,
            ast::Step::LinkConstraint(link) => match (link.left(), link.right()) {
                (Some(left), Some(right)) => {
                    Stage::Link(self.unquoted(left.syntax()), self.unquoted(right.syntax()))
                }
                _ => Stage::Broken,
            },
        }
    }

    /// The pipeline of a branch, which a query that parses has; else one of a
    /// single broken stage.
    // unproved(library): it reads a rowan tree
    fn body(&mut self, of: Option<&ast::Pipeline>, around: &SyntaxNode) -> Pipeline {
        if let Some(of) = of {
            return self.pipeline(of);
        }
        let at = span(around);
        let broken = Step {
            at,
            is: Stage::Broken,
            searches: false,
            groups: false,
            calls: Vec::new(),
        };
        Pipeline {
            at,
            steps: vec![broken],
        }
    }

    // unproved(library): it reads a rowan tree
    fn matching(&mut self, of: &ast::MatchStatement) -> Stage {
        let Some(field) = of.field() else {
            return Stage::Broken;
        };
        let field = self.arg(field.syntax());
        let mut branches = Vec::new();
        for branch in of.match_branches() {
            let guard = branch.guard();
            let at = span(guard.as_ref().map_or(branch.syntax(), AstNode::syntax));
            let guard = guard.map_or(Guard::Broken, |guard| self.guard(&guard));
            let body = branch.body();
            branches.push(Matched {
                at,
                guard,
                body: self.body(body.as_ref(), branch.syntax()),
            });
        }
        Stage::Match(field, branches)
    }

    // unproved(library): it reads a rowan tree
    fn guard(&mut self, of: &ast::MatchGuard) -> Guard {
        match of {
            ast::MatchGuard::UnquotedPattern(_) | ast::MatchGuard::String(_) => {
                // A bare `*` is the branch for every value that is left.
                match self.written(of.syntax()) {
                    "*" => Guard::Rest,
                    written => Guard::Pattern(unquote(written)),
                }
            }
            ast::MatchGuard::Boolean(_) => Guard::Rest,
            ast::MatchGuard::Regex(regex) => Guard::Regex(self.regex(regex)),
            ast::MatchGuard::FunctionCall(call) => Guard::Call(Called::Plain(self.call(call))),
            ast::MatchGuard::NegatedFunctionCall(negated) => Guard::Call(self.negated(negated)),
            ast::MatchGuard::QueryParameter(of) => Guard::Parameter(self.parameter(of)),
        }
    }

    // unproved(library): it reads a rowan tree
    fn called(&mut self, of: &ast::CallStep) -> Called {
        match of {
            ast::CallStep::FunctionCall(call) => Called::Plain(self.call(call)),
            ast::CallStep::NegatedFunctionCall(negated) => self.negated(negated),
        }
    }

    /// `!f()`.
    // unproved(library): it reads a rowan tree
    fn negated(&mut self, of: &ast::NegatedFunctionCall) -> Called {
        let Some(function) = of.function() else {
            return Called::Broken;
        };
        let mut call = self.call(&function);
        call.negated = true;
        Called::Not(span(of.syntax()), call)
    }

    // unproved(library): it reads a rowan tree
    fn call(&mut self, of: &ast::FunctionCall) -> Call {
        let written = of.name().map_or("", |n| self.written(n.syntax()));
        let function = Catalog::cached().function(written);
        let mut call = Call {
            at: span(of.syntax()),
            name: function.map_or_else(|| written.to_owned(), |f| f.name.clone()),
            known: function.is_some(),
            args: Vec::new(),
            stray: false,
            negated: false,
        };
        let Some(list) = of.arguments() else {
            return call;
        };
        for argument in list.call_arguments() {
            let (value, stray) = argued(self.text, function, &argument);
            call.stray |= stray;
            if let Some((name, value)) = value {
                let value = self.arg(&value);
                call.args.push((name, value));
            }
        }
        call
    }

    // unproved(library): it reads a rowan tree
    fn element(&mut self, of: &ast::ArrayElement) -> Arg {
        match of {
            ast::ArrayElement::AttributedExpr(of) => self.arg(of.syntax()),
            ast::ArrayElement::Assignment(of) => self.arg(of.syntax()),
        }
    }

    /// The node of a value given to a parameter, or of an element.
    // unproved(library): it reads a rowan tree
    fn arg(&mut self, node: &SyntaxNode) -> Arg {
        let at = span(node);
        let broken = || {
            Given::Expr(Expr {
                at,
                is: Kind::Broken,
            })
        };
        let is = if let Some(expr) = ast::Expr::cast(node.clone()) {
            Given::Expr(self.expr(&expr))
        } else if node.kind() == SyntaxKind::ARGUMENT_NAME {
            let written = self.written(node);
            Given::Word(written.to_owned(), unquote(written))
        } else if let Some(of) = ast::Assignment::cast(node.clone()) {
            self.assignment(&of).map_or_else(broken, Given::Assign)
        } else if let Some(of) = ast::AttributedExpression::cast(node.clone()) {
            self.with(&of)
        } else {
            broken()
        };
        Arg { at, is }
    }

    /// `{ … } include: [a, b]`.
    // unproved(library): it reads a rowan tree
    fn with(&mut self, of: &ast::AttributedExpression) -> Given {
        let mut attributes = Vec::new();
        for attribute in of.expression_attributes() {
            let name = attribute
                .name()
                .map(|n| self.written(n.syntax()).to_owned())
                .unwrap_or_default();
            let value = self.part(attribute.value(), attribute.syntax());
            attributes.push((name, value));
        }
        let expr = self.part(of.expression(), of.syntax());
        Given::With(expr, attributes)
    }

    /// An expression that another part has, which may lack it.
    // unproved(library): it reads a rowan tree
    fn part(&mut self, of: Option<ast::Expr>, around: &SyntaxNode) -> Expr {
        match of {
            Some(of) => self.expr(&of),
            None => Expr {
                at: span(around),
                is: Kind::Broken,
            },
        }
    }

    // unproved(library): it reads a rowan tree
    fn assignment(&mut self, of: &ast::Assignment) -> Option<Assignment> {
        let (field, value) = (of.field()?, of.value()?);
        Some(Assignment {
            field: Box::new(self.arg(field.syntax())),
            value: Box::new(self.expr(&value)),
        })
    }

    // unproved(library): it reads a rowan tree
    fn filter(&mut self, of: &ast::Filter) -> Filter {
        let of = unparen(of.clone());
        let at = span(of.syntax());
        if self.depth >= DEEPEST {
            return Filter { at, is: Asks::Deep };
        }
        self.depth += 1;
        let is = self.asks(&of);
        self.depth -= 1;
        Filter { at, is }
    }

    /// What a filter without parentheses asks.
    // unproved(library): it reads a rowan tree
    fn asks(&mut self, of: &ast::Filter) -> Asks {
        match of {
            ast::Filter::AndFilter(_) | ast::Filter::OrFilter(_) => {
                let mut parts = Vec::new();
                for part in flatten(of) {
                    parts.push(self.filter(&part));
                }
                if of.syntax().kind() == SyntaxKind::AND_FILTER {
                    Asks::And(parts)
                } else {
                    Asks::Or(parts)
                }
            }
            ast::Filter::NotFilter(not) => match not.operand() {
                Some(operand) => Asks::Not(Box::new(self.filter(&operand))),
                None => Asks::Broken,
            },
            ast::Filter::ParenthesizedFilter(_) => Asks::Broken,
            ast::Filter::FieldFilter(of) => self.compared(of),
            ast::Filter::FreeText(free) => match free.value() {
                Some(value) => Asks::Free(self.free(&value)),
                None => Asks::Broken,
            },
            ast::Filter::Boolean(of) => Asks::Bool(of.true_token().is_some()),
        }
    }

    // unproved(library): it reads a rowan tree
    fn compared(&self, of: &ast::FieldFilter) -> Asks {
        let (Some(field), Some(operator), Some(value)) = (of.field(), of.operator(), of.value())
        else {
            return Asks::Broken;
        };
        let Some(sign) = Sign::of(operator.text()) else {
            return Asks::Broken;
        };
        Asks::Field(Compared {
            field: Some(self.unquoted(field.syntax())),
            field_at: span(field.syntax()),
            sign,
            value: match &value {
                ast::FilterOperand::Regex(of) => Operand::Regex(self.regex(of)),
                ast::FilterOperand::QueryParameter(of) => Operand::Parameter(self.parameter(of)),
                _ => Operand::Text(self.unquoted(value.syntax())),
            },
            value_at: span(value.syntax()),
        })
    }

    // unproved(library): it reads a rowan tree
    fn free(&self, of: &ast::FreeTextValue) -> Operand {
        match of {
            ast::FreeTextValue::Regex(of) => Operand::Regex(self.regex(of)),
            ast::FreeTextValue::QueryParameter(of) => Operand::Parameter(self.parameter(of)),
            _ => Operand::Text(self.unquoted(of.syntax())),
        }
    }

    // unproved(library): it reads a rowan tree
    fn regex(&self, of: &ast::Regex) -> Regex {
        let pattern = of.pattern().map_or("", |p| {
            let range = std::ops::Range::<usize>::from(p.syntax().text_range());
            self.text.get(range).unwrap_or_default()
        });
        let flags = of.flags().map_or("", |f| self.written(f.syntax()));
        Regex {
            pattern: pattern.to_owned(),
            flags: flags.to_owned(),
        }
    }

    // unproved(library): it reads a rowan tree
    fn parameter(&self, of: &ast::QueryParameter) -> Parameter {
        let value = of.default().and_then(|d| d.value());
        let name = of.name().map(|n| self.unquoted(n.syntax()));
        Parameter {
            name: name.unwrap_or_default(),
            default: value.map(|v| self.unquoted(v.syntax())),
        }
    }

    // unproved(library): it reads a rowan tree
    fn expr(&mut self, of: &ast::Expr) -> Expr {
        let at = span(of.syntax());
        if self.depth >= DEEPEST && has_parts(of) {
            return Expr { at, is: Kind::Deep };
        }
        self.depth += 1;
        let is = self.kind(of);
        self.depth -= 1;
        Expr { at, is }
    }

    // unproved(library): it reads a rowan tree
    fn kind(&mut self, of: &ast::Expr) -> Kind {
        match of {
            ast::Expr::String(_) => Kind::Text(self.unquoted(of.syntax())),
            ast::Expr::Number(_) => Kind::Number(self.written(of.syntax()).to_owned()),
            ast::Expr::Boolean(_) => {
                let written = self.written(of.syntax());
                Kind::Bool(written.eq_ignore_ascii_case("true"), written.to_owned())
            }
            ast::Expr::FieldName(_) | ast::Expr::Tag(_) | ast::Expr::UnquotedPattern(_) => {
                Kind::Name(self.unquoted(of.syntax()))
            }
            ast::Expr::ParenthesizedExpression(of) => match of.expression() {
                Some(inner) => Kind::Paren(Box::new(self.arg(inner.syntax()))),
                None => Kind::Broken,
            },
            ast::Expr::UnaryExpression(of) => self.unary(of),
            ast::Expr::BinaryExpression(of) => self.binary(of),
            ast::Expr::FunctionCall(of) => Kind::Call(self.call(of)),
            ast::Expr::QueryParameter(of) => Kind::Parameter(self.parameter(of)),
            ast::Expr::Array(of) => {
                let mut elements = Vec::new();
                for element in of.array_elements() {
                    elements.push(self.element(&element));
                }
                Kind::Array(elements)
            }
            ast::Expr::Subquery(of) => Kind::Subquery(self.subquery(Some(of))),
            ast::Expr::NamedSubquery(of) => match of.name() {
                Some(name) => {
                    let name = self.written(name.syntax()).to_owned();
                    Kind::Named(name, self.subquery(of.query().as_ref()))
                }
                None => Kind::Broken,
            },
        }
    }

    // unproved(library): it reads a rowan tree
    fn subquery(&mut self, of: Option<&ast::Subquery>) -> Option<Pipeline> {
        let pipeline = of?.pipeline()?;
        Some(self.pipeline(&pipeline))
    }

    // unproved(library): it reads a rowan tree
    fn unary(&mut self, of: &ast::UnaryExpression) -> Kind {
        let all = self.written(of.syntax());
        if is_number(all) {
            return Kind::Signed(all.to_owned());
        }
        let not = all.starts_with('!');
        match of.operand() {
            Some(operand) if not => Kind::Not(Box::new(self.expr(&operand))),
            Some(operand) => Kind::Minus(Box::new(self.expr(&operand))),
            None => Kind::Broken,
        }
    }

    /// The parts, and the operators between them.
    // unproved(library): it reads a rowan tree
    fn binary(&mut self, of: &ast::BinaryExpression) -> Kind {
        let mut operators = Vec::new();
        for element in of.syntax().children_with_tokens() {
            if let Some(token) = element.into_token() {
                operators.extend(Operator::of(token.text()));
            }
        }
        let mut operands = Vec::new();
        for operand in of.exprs() {
            operands.push(self.expr(&operand));
        }
        Kind::Binary(operands, operators)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Pipeline {
        let (tree, parse) = crate::parser::parse(text);
        assert!(parse.errors.is_empty(), "{text}: {:?}", parse.errors);
        pipeline(text, &tree).unwrap()
    }

    /// The one stage of a query.
    fn stage(text: &str) -> Stage {
        let [step] = <[Step; 1]>::try_from(read(text).steps).unwrap();
        step.is
    }

    fn filter(text: &str) -> Asks {
        match stage(text) {
            Stage::Filter(filter) => filter.is,
            other => panic!("{text}: {other:?}"),
        }
    }

    /// What `x := …` gives its column.
    fn value(text: &str) -> Kind {
        match stage(&format!("x := {text}")) {
            Stage::Assign(of) => {
                assert_eq!(of.field.literal().as_deref(), Some("x"), "{text}");
                of.value.is
            }
            other => panic!("{text}: {other:?}"),
        }
    }

    /// How many parentheses, `!` and `-` are around what is in them.
    fn levels(mut of: Kind) -> (usize, Kind) {
        let mut levels = 0;
        loop {
            of = match of {
                Kind::Paren(inner) => match inner.is {
                    Given::Expr(inner) => inner.is,
                    other => panic!("{other:?}"),
                },
                Kind::Not(inner) | Kind::Minus(inner) => inner.is,
                other => return (levels, other),
            };
            levels += 1;
        }
    }

    #[test]
    fn a_string_keeps_the_backslashes_a_pattern_needs() {
        assert_eq!(unquote(r#""a\\db\d \"c\" \t""#), "a\\db\\d \"c\" \t");
        assert_eq!(unquote(r#""\x41\u00e9\xZZ""#), "Aé\\xZZ");
        assert_eq!(unquote("\"a\\\nb\\\""), "ab\\");
        assert_eq!(unquote("bare"), "bare");
        assert_eq!(unquote("\""), "\"");
    }

    #[test]
    fn a_number_is_digits_and_no_more() {
        for yes in ["1", "-2.5", "+3e4", "007", "1E-2"] {
            assert!(is_number(yes), "{yes}");
        }
        for no in [
            "", "1.", ".5", "1.2.3", "inf", "nan", "0x1", "1_0", "1e", "--1",
        ] {
            assert!(!is_number(no), "{no}");
        }
    }

    #[test]
    fn a_chain_of_one_connective_is_one_list() {
        let Asks::And(parts) = filter("(a=1 and (b=2 and c=3)) d=4") else {
            panic!("no chain");
        };
        assert_eq!(parts.len(), 4);
        let Asks::And(parts) = filter("a=1 (b=2 or c=3)") else {
            panic!("no chain");
        };
        assert!(matches!(&parts[1].is, Asks::Or(of) if of.len() == 2));
    }

    #[test]
    fn a_place_has_no_space_or_comment_around_it() {
        let text = "/* one */ a = 1 // two\n | count()";
        let of = read(text);
        let at = of.steps[0].at;
        assert_eq!(text.get(at.start..at.end), Some("a = 1"));
        let at = of.steps[1].at;
        assert_eq!(text.get(at.start..at.end), Some("count()"));
    }

    #[test]
    fn a_step_says_what_is_found_by_walking_it() {
        let of =
            read("foo | wildcard(\"a*\") | wildcard(field=b, pattern=\"a*\") | $s() | a=/(?<b>.)/");
        let searches: Vec<bool> = of.steps.iter().map(|s| s.searches).collect();
        assert_eq!(searches, [true, true, false, false, false]);
        let groups: Vec<bool> = of.steps.iter().map(|s| s.groups).collect();
        assert_eq!(groups, [false, false, false, false, true]);
        assert_eq!(of.steps[3].calls.len(), 1);
    }

    #[test]
    fn a_call_says_what_fits_no_parameter() {
        let Stage::Call(call) = stage("count(a, as=b)") else {
            panic!("no call");
        };
        assert!(!call.stray);
        assert_eq!(call.literal("field").as_deref(), Some("a"));
        assert_eq!(call.output().as_deref(), Some("b"));
        let Stage::Call(call) = stage("count(a, zzq=b)") else {
            panic!("no call");
        };
        assert!(call.stray);
        assert_eq!(call.literal("zzq").as_deref(), Some("b"));
    }

    #[test]
    fn what_is_too_deep_is_said_to_be_and_a_name_never_is() {
        // The stage is one level, and each parenthesis another.
        let nested = |n: usize, of: &str| format!("{}{of}{}", "(".repeat(n), ")".repeat(n));
        assert_eq!(
            levels(value(&nested(DEEPEST - 1, "y"))),
            (DEEPEST - 1, Kind::Name("y".to_owned()))
        );
        assert_eq!(
            levels(value(&nested(DEEPEST, "y"))),
            (DEEPEST - 1, Kind::Deep)
        );
        assert_eq!(
            levels(value(&nested(DEEPEST - 1, "f(y)"))),
            (DEEPEST - 1, Kind::Deep)
        );
    }

    #[test]
    fn a_column_that_is_set_has_its_name_at_any_depth() {
        fn names(of: &Pipeline, out: &mut Vec<Option<String>>) {
            for step in &of.steps {
                match &step.is {
                    Stage::Case(branches) => branches.iter().for_each(|b| names(b, out)),
                    Stage::Assign(of) => out.push(of.field.literal()),
                    _ => {}
                }
            }
        }
        for deep in 0..=DEEPEST {
            let text = format!("{}y := 1{}", "case { ".repeat(deep), " }".repeat(deep));
            let mut out = Vec::new();
            names(&read(&text), &mut out);
            // At the last level the stage itself is too deep.
            let expected = if deep < DEEPEST {
                vec![Some("y".to_owned())]
            } else {
                Vec::new()
            };
            assert_eq!(out, expected, "{deep}");
        }
    }

    #[test]
    fn a_tree_is_trimmed_to_the_tokens_that_are_in_it() {
        let text = "/* one */ a=1 // two";
        let (tree, _) = crate::parser::parse(text);
        assert_eq!(span(&tree), ByteSpan::new(10, 13));
        // Nothing but a comment: the node's own range.
        let (tree, _) = crate::parser::parse("/* one */");
        assert_eq!(span(&tree), ByteSpan::new(0, 9));
    }

    /// The one call of a query.
    fn call(text: &str) -> Call {
        match stage(text) {
            Stage::Call(call) => call,
            other => panic!("{text}: {other:?}"),
        }
    }

    fn name(of: &str) -> Kind {
        Kind::Name(of.to_owned())
    }

    #[test]
    fn each_sign_of_a_filter_is_read_and_written_back() {
        for (written, sign, back) in [
            ("=", Sign::Eq, "="),
            ("!=", Sign::Ne, "!="),
            ("like", Sign::Like, "like"),
            ("<", Sign::Lt, "<"),
            ("<=", Sign::Le, "<="),
            (">", Sign::Gt, ">"),
            (">=", Sign::Ge, ">="),
        ] {
            let Asks::Field(of) = filter(&format!("a {written} 1")) else {
                panic!("{written}");
            };
            assert_eq!(of.sign, sign, "{written}");
            assert_eq!(sign.as_str(), back);
        }
    }

    #[test]
    fn each_operator_of_an_expression_is_read_and_written_back() {
        for (written, operator) in [
            ("==", Operator::Eq),
            ("!=", Operator::Ne),
            ("<", Operator::Lt),
            ("<=", Operator::Le),
            (">", Operator::Gt),
            (">=", Operator::Ge),
            ("<=>", Operator::Link),
            ("+", Operator::Add),
            ("-", Operator::Subtract),
            ("*", Operator::Multiply),
            ("/", Operator::Divide),
            ("%", Operator::Modulo),
        ] {
            let Kind::Binary(operands, operators) = value(&format!("a {written} b")) else {
                panic!("{written}");
            };
            assert_eq!(operands.len(), 2, "{written}");
            assert_eq!(operators, [operator], "{written}");
            assert_eq!(operator.as_str(), written);
        }
    }

    #[test]
    fn what_stands_before_an_operand_is_told_apart() {
        match value("!a") {
            Kind::Not(of) => assert_eq!(of.is, name("a")),
            other => panic!("{other:?}"),
        }
        match value("- a") {
            Kind::Minus(of) => assert_eq!(of.is, name("a")),
            other => panic!("{other:?}"),
        }
    }

    #[test]
    fn a_value_is_an_expression_or_the_elements_of_an_array() {
        let Kind::Array(elements) = value("[a, b]") else {
            panic!("no array");
        };
        let expr = elements[0].expr().expect("an expression");
        assert_eq!(expr.is, name("a"));
        assert_eq!(elements[0].elements(), std::slice::from_ref(&elements[0]));
        let array = Arg::of(Expr {
            at: ByteSpan::new(0, 6),
            is: Kind::Array(elements.clone()),
        });
        assert_eq!(array.elements(), elements);
        let word = Arg {
            at: ByteSpan::new(0, 1),
            is: Given::Word("a".to_owned(), "a".to_owned()),
        };
        assert_eq!(word.expr(), None);
    }

    #[test]
    fn an_element_that_assigns_and_an_argument_with_attributes_are_said_to_be() {
        let Kind::Array(elements) = value("[n := count()]") else {
            panic!("no array");
        };
        assert!(
            matches!(&elements[0].is, Given::Assign(of) if of.field.literal().as_deref() == Some("n"))
        );
        let of = call("correlate(a: {x=1} include: [y])");
        assert!(
            of.args
                .iter()
                .any(|(_, arg)| matches!(arg.is, Given::With(..))),
            "{of:?}"
        );
    }

    #[test]
    fn a_call_knows_the_catalogue_and_its_output() {
        let of = call("count()");
        assert_eq!(of.function().map(|f| f.name.as_str()), Some("count"));
        assert_eq!(of.output().as_deref(), Some("_count"));
        assert!(call("zzz()").function().is_none());
        let of = call("groupBy([a, b])");
        assert_eq!(
            of.all("field"),
            of.every("field").into_iter().cloned().collect::<Vec<_>>()
        );
        assert_eq!(of.all("field").len(), 2);
    }

    #[test]
    fn a_value_without_a_name_goes_to_the_parameter_that_takes_one() {
        let value = Arg {
            at: ByteSpan::new(0, 1),
            is: Given::Word("a".to_owned(), "a".to_owned()),
        };
        let mut of = Call::bare("count", ByteSpan::new(0, 5));
        of.unnamed(value.clone());
        assert_eq!(of.args, [("field".to_owned(), value.clone())]);
        assert!(!of.stray);
        let mut of = Call::bare("zzz", ByteSpan::new(0, 3));
        of.unnamed(value.clone());
        assert_eq!(of.args, [(String::new(), value.clone())]);
        assert!(of.stray);
        // One that fits does not take back what did not.
        of.name = "count".to_owned();
        of.known = true;
        of.unnamed(value);
        assert!(of.stray);
    }

    #[test]
    fn a_pattern_and_a_parameter_are_told_apart_from_text() {
        let regex = Operand::Regex(Regex {
            pattern: "a".to_owned(),
            flags: "i".to_owned(),
        });
        let parameter = Operand::Parameter(Parameter {
            name: "p".to_owned(),
            default: None,
        });
        for (text, value) in [("x = /a/i", &regex), ("x = ?p", &parameter)] {
            let Asks::Field(of) = filter(text) else {
                panic!("{text}");
            };
            assert_eq!(&of.value, value, "{text}");
        }
        assert_eq!(filter("/a/i"), Asks::Free(regex));
        assert_eq!(filter("?p"), Asks::Free(parameter));
    }

    #[test]
    fn a_stage_says_what_kind_it_is() {
        assert!(
            matches!(stage("!cidr(a, subnet=b)"), Stage::Not(of) if of.name == "cidr" && of.negated)
        );
        assert!(matches!(
            stage("x =~ count()"),
            Stage::Into(field, Called::Plain(of))
                if field.literal().as_deref() == Some("x") && of.name == "count"
        ));
        assert_eq!(
            stage("a <=> b"),
            Stage::Link("a".to_owned(), "b".to_owned())
        );
        let Kind::Subquery(Some(of)) = value("{ a=1 }") else {
            panic!("no subquery");
        };
        assert_eq!(of.steps.len(), 1);
    }

    #[test]
    fn what_stands_beside_is_no_deeper() {
        let of = read(&vec!["count()"; 2 * DEEPEST].join(" | "));
        assert!(of.steps.iter().all(|s| matches!(s.is, Stage::Call(_))));
        let Asks::And(parts) = filter(&vec!["a=1"; 2 * DEEPEST].join(" and ")) else {
            panic!("no chain");
        };
        assert!(parts.iter().all(|p| matches!(p.is, Asks::Field(_))));
    }

    #[test]
    fn a_chain_of_the_other_connective_stays_its_own_part() {
        let Asks::Or(parts) = filter("c=3 or (a=1 and b=2)") else {
            panic!("no chain");
        };
        assert_eq!(parts.len(), 2);
        assert!(matches!(&parts[1].is, Asks::And(of) if of.len() == 2));
    }
}
