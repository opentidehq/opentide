//! The JSON form of a module, made in Rust: a type for each kind of part, whose
//! constructors ask for every key the specification requires, so a lowering that
//! forgets one does not compile.
//!
//! What is made here is a draft. It is a module only once `crate::seal` has
//! checked it.
//!
//! Verus: out of scope (rule 1): each function writes the one key its name says;
//! `opentide_mir::check`, which is proved, refuses whatever is wrong

use std::marker::PhantomData;

use opentide_core::ByteSpan;
use opentide_mir::{Kind as Is, Value as Known, as_text};

pub use opentide_mir::Json;

use crate::words::{
    As, BoxRows, Case, Clash, Clock, Depends, Dialect, Dir, DropKeep, Edge, Elements, JoinKind,
    KeepTies, ListKey, Maps, Method, MissingKey, OfOne, OnEmpty, OnFailure, Over, PastApply,
    PastGroups, PastKeep, PickKind, Place, Quantor, Repeats, Span, StepTies, Truth, Wildcards,
    WordPart,
};

/// Something a key can hold.
pub trait Value {
    /// Its JSON.
    fn json(self) -> Json;
}

fn made(kind: Is) -> Json {
    Json { at: 0, kind }
}

/// A text.
#[must_use]
pub fn text(of: &str) -> Json {
    made(Is::Str(of.to_owned()))
}

/// A whole number.
#[must_use]
pub fn int(of: i64) -> Json {
    made(Is::Int(of))
}

/// `true` or `false`.
#[must_use]
pub fn boolean(of: bool) -> Json {
    made(Is::Bool(of))
}

/// A list.
#[must_use]
pub fn list(of: Vec<Json>) -> Json {
    made(Is::List(of))
}

/// An object.
#[must_use]
pub fn object(of: Vec<(&str, Json)>) -> Json {
    made(Is::Object(
        of.into_iter().map(|(k, v)| (k.to_owned(), v)).collect(),
    ))
}

/// The same value once more.
#[must_use]
pub fn copy(of: &Json) -> Json {
    Json {
        at: of.at,
        kind: match &of.kind {
            Is::Null => Is::Null,
            Is::Bool(b) => Is::Bool(*b),
            Is::Int(n) => Is::Int(*n),
            Is::Huge(minus, digits) => Is::Huge(*minus, digits.clone()),
            Is::Real(bits) => Is::Real(*bits),
            Is::Str(s) => Is::Str(s.clone()),
            Is::List(items) => Is::List(items.iter().map(copy).collect()),
            Is::Object(members) => {
                Is::Object(members.iter().map(|(k, v)| (k.clone(), copy(v))).collect())
            }
        },
    }
}

/// What is under a key of an object.
#[must_use]
pub fn under<'j>(of: &'j Json, key: &str) -> Option<&'j Json> {
    match &of.kind {
        Is::Object(members) => members.iter().find(|(k, _)| k == key).map(|(_, v)| v),
        _ => None,
    }
}

fn put(of: &mut Json, key: &str, value: Json) {
    if let Is::Object(members) = &mut of.kind {
        match members.iter_mut().find(|(k, _)| k == key) {
            Some((_, old)) => *old = value,
            None => members.push((key.to_owned(), value)),
        }
    }
}

impl Value for Json {
    fn json(self) -> Json {
        self
    }
}
impl Value for bool {
    fn json(self) -> Json {
        boolean(self)
    }
}
impl Value for String {
    fn json(self) -> Json {
        text(&self)
    }
}

impl Value for &str {
    fn json(self) -> Json {
        text(self)
    }
}
/// A count.
impl Value for u32 {
    fn json(self) -> Json {
        int(i64::from(self))
    }
}

/// A length of time, in nanoseconds.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Duration(pub i64);

impl Duration {
    /// So many seconds; as many as fit where that is too many.
    #[must_use]
    pub const fn seconds(of: i64) -> Self {
        Self(of.saturating_mul(1_000_000_000))
    }

    /// As a module writes it: `1h30m`.
    #[must_use]
    pub fn text(self) -> String {
        as_text(&Known::Duration(self.0)).unwrap_or_default()
    }
}
impl Value for Duration {
    fn json(self) -> Json {
        text(&self.text())
    }
}

/// Who set a value that the query does not write.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum From {
    /// A key of the rule's platform block.
    Rule,
    /// "The author could have stated another."
    Default,
    /// "No text can change it."
    Engine,
}
impl Value for From {
    fn json(self) -> Json {
        text(match self {
            Self::Rule => "rule",
            Self::Default => "default",
            Self::Engine => "engine",
        })
    }
}

/// Why a value is open, and the name that all values with the same answer
/// share. A query's come from its profile ([`crate::profile::Profile::unknown`]), so
/// that the `id` is the name of a row; a rule's, from who reads its block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unknown {
    pub(crate) id: String,
    pub(crate) reason: String,
}

impl Unknown {
    /// One that a platform's documentation leaves open: `sentinel::alert_cap`.
    #[must_use]
    pub fn new(id: &str, reason: &str) -> Self {
        Self {
            id: id.to_owned(),
            reason: reason.to_owned(),
        }
    }
}

fn open(why: &Unknown, candidates: Option<Vec<Json>>) -> Json {
    object(vec![
        ("open", candidates.map_or_else(|| text("any"), list)),
        ("id", text(&why.id)),
        ("reason", text(&why.reason)),
    ])
}

/// An option, an order or a name: the one it is, or several of which nobody
/// says which.
pub struct Choice<T> {
    json: Json,
    of: PhantomData<T>,
}

impl<T: Value> Choice<T> {
    /// The value it has.
    #[must_use]
    pub fn of(value: T) -> Self {
        Self {
            json: value.json(),
            of: PhantomData,
        }
    }

    /// One of two.
    #[must_use]
    pub fn open(why: &Unknown, one: T, other: T) -> Self {
        Self {
            json: open(why, Some(vec![one.json(), other.json()])),
            of: PhantomData,
        }
    }

    /// Any value the key takes.
    #[must_use]
    pub fn any(why: &Unknown) -> Self {
        Self {
            json: open(why, None),
            of: PhantomData,
        }
    }
}
impl<T: Value> std::convert::From<T> for Choice<T> {
    fn from(value: T) -> Self {
        Self::of(value)
    }
}
impl<T> Value for Choice<T> {
    fn json(self) -> Json {
        self.json
    }
}

/// A count or a length of time a node takes, with who set it.
pub struct Limit<T> {
    json: Json,
    of: PhantomData<T>,
}

impl<T: Value> Limit<T> {
    /// The query states it.
    #[must_use]
    pub fn stated(value: T) -> Self {
        Self {
            json: value.json(),
            of: PhantomData,
        }
    }

    /// Something else does.
    #[must_use]
    pub fn by(from: From, value: T) -> Self {
        Self {
            json: object(vec![("value", value.json()), ("from", from.json())]),
            of: PhantomData,
        }
    }

    /// Nobody says what it is; `example`, what the vendor shows.
    #[must_use]
    pub fn any(why: &Unknown, example: Option<T>) -> Self {
        let mut json = open(why, None);
        if let Some(example) = example {
            put(&mut json, "example", example.json());
        }
        Self {
            json,
            of: PhantomData,
        }
    }
}
impl<T> Value for Limit<T> {
    fn json(self) -> Json {
        self.json
    }
}

/// An expansion a part comes from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Via {
    /// The name of what was expanded.
    pub name: String,
    /// Where the query's text calls it.
    pub at: Option<ByteSpan>,
    /// Where its definition is from: `query`, or what the context calls it.
    pub definition: String,
}

fn span(at: ByteSpan) -> Json {
    list(vec![place(at.start), place(at.end)])
}

fn place(at: usize) -> Json {
    int(i64::try_from(at).unwrap_or(i64::MAX))
}

/// A part of a module.
macro_rules! parts {
    ($($(#[$doc:meta])* $name:ident),+) => {
        $(
            $(#[$doc])*
                        pub struct $name(Json);

            impl Value for $name {
                fn json(self) -> Json { self.0 }
            }

            impl $name {
                /// What it is so far.
                #[must_use]
                pub const fn draft(&self) -> &Json { &self.0 }

                /// The same part once more.
                #[must_use]
                pub fn again(&self) -> Self { Self(copy(&self.0)) }

                /// With a key it need not have.
                #[must_use]
                pub fn with(mut self, key: &str, value: impl Value) -> Self {
                    put(&mut self.0, key, value.json());
                    self
                }

                /// Where the query writes it, and the expansions around it. A
                /// part that has its place already keeps it.
                #[must_use]
                pub fn at(mut self, at: ByteSpan, via: &[Via]) -> Self {
                    if under(&self.0, "at").is_none() {
                        put(&mut self.0, "at", span(at));
                        if !via.is_empty() {
                            put(&mut self.0, "via", list(via.iter().map(step).collect()));
                        }
                    }
                    self
                }

                /// The operator as the query writes it.
                #[must_use]
                pub fn written(self, operator: &str) -> Self {
                    self.with("written", operator)
                }
            }
        )+
    };
}

fn step(via: &Via) -> Json {
    let mut of = vec![("name", text(&via.name))];
    if let Some(at) = via.at {
        of.push(("at", span(at)));
    }
    of.push(("definition", text(&via.definition)));
    object(of)
}

parts! {
    /// A value computed from a row.
    Term,
    /// A test on a row: true, false or unknown.
    Predicate,
    /// A table.
    Plan,
    /// A value of many rows.
    Aggregate,
    /// A step of a sequence.
    Step
}

/// Which side of a join, or which step, a column is read from.
pub type Side<'s> = Option<&'s str>;

/// A constant.
pub enum Constant {
    /// No value.
    Missing,
    /// `true` or `false`.
    Bool(bool),
    /// A whole number.
    Int(i64),
    /// Any other number.
    Real(f64),
    /// A text.
    Text(String),
    /// A time, in nanoseconds since the epoch.
    Time(i64),
    /// A length of time.
    Duration(Duration),
    /// An address, as it is written.
    Ip(String),
    /// A list or a map, in JSON.
    Json(Json),
}

impl Constant {
    fn json(self) -> (Json, Option<&'static str>) {
        match self {
            Self::Missing => (made(Is::Null), None),
            Self::Bool(b) => (boolean(b), None),
            Self::Int(n) => (int(n), None),
            Self::Real(x) => (made(Is::Real(x.to_bits())), Some("real")),
            Self::Text(s) => (text(&s), None),
            Self::Time(at) => (
                text(&as_text(&Known::Time(at)).unwrap_or_default()),
                Some("time"),
            ),
            Self::Duration(d) => (d.json(), Some("duration")),
            Self::Ip(a) => (text(&a), Some("ip")),
            Self::Json(j) => (j, None),
        }
    }
}

fn terms(of: Vec<Term>) -> Json {
    list(of.into_iter().map(Value::json).collect())
}

fn names(of: Vec<String>) -> Json {
    list(of.iter().map(|n| text(n)).collect())
}

fn pairs(of: Vec<(String, Term)>) -> Json {
    list(
        of.into_iter()
            .map(|(name, term)| list(vec![text(&name), term.0]))
            .collect(),
    )
}

impl Term {
    /// A column of the row.
    #[must_use]
    pub fn field(name: &str, side: Side<'_>) -> Self {
        // No event has a field without a name, and a module cannot say one.
        // What a vendor makes of it is not said, so it is a box.
        if name.is_empty() {
            let of = Argument::Of(Self::text(name));
            return Self::boxed(Boxed::new("field", Why::Unsupported, vec![of]));
        }
        let mut of = vec![("field", text(name))];
        if let Some(side) = side {
            of.push(("of", text(side)));
        }
        Self(object(of))
    }

    /// A constant the query writes.
    #[must_use]
    pub fn constant(of: Constant) -> Self {
        let (value, kind) = of.json();
        let mut members = vec![("const", value)];
        if let Some(kind) = kind {
            members.push(("type", text(kind)));
        }
        Self(object(members))
    }

    /// A text the query writes.
    #[must_use]
    pub fn text(of: &str) -> Self {
        Self::constant(Constant::Text(of.to_owned()))
    }

    /// A core function of its arguments. Its options go in with [`Self::with`].
    #[must_use]
    pub fn call(function: &str, args: Vec<Self>) -> Self {
        Self(object(vec![
            ("call", text(function)),
            ("args", terms(args)),
        ]))
    }

    /// The first term whose predicate is true.
    #[must_use]
    pub fn choose(cases: Vec<(Predicate, Self)>, otherwise: Option<Self>) -> Self {
        let cases = cases
            .into_iter()
            .map(|(when, then)| list(vec![when.0, then.0]))
            .collect();
        let of = Self(object(vec![("choose", list(cases))]));
        match otherwise {
            Some(otherwise) => of.with("else", otherwise),
            None => of,
        }
    }

    /// A predicate as a value.
    #[must_use]
    pub fn bool(of: Predicate) -> Self {
        Self(object(vec![("bool", of.0)]))
    }

    /// A column of a plan's one row.
    #[must_use]
    pub fn scalar(plan: Plan, column: &str) -> Self {
        Self(object(vec![("scalar", plan.0), ("column", text(column))]))
    }

    /// The run's time.
    #[must_use]
    pub fn now() -> Self {
        Self(object(vec![("run", text("now"))]))
    }

    /// The start of the window the run reads, or its end.
    #[must_use]
    pub fn edge(start: bool) -> Self {
        Self(object(vec![(
            "run",
            text(if start { "start" } else { "end" }),
        )]))
    }

    /// A value `apply` or `scalar` passes in.
    #[must_use]
    pub fn param(name: &str) -> Self {
        Self(object(vec![("param", text(name))]))
    }

    /// The element a list function, `some` or `every` looks at.
    #[must_use]
    pub fn element(name: &str) -> Self {
        Self(object(vec![("element", text(name))]))
    }

    /// Every value of the row.
    #[must_use]
    pub fn row() -> Self {
        Self(object(vec![("row", text("values"))]))
    }

    /// A call nobody can compute.
    #[must_use]
    pub fn boxed(of: Boxed) -> Self {
        Self(of.json(None))
    }

    /// One of two terms.
    #[must_use]
    pub fn open(why: &Unknown, one: Self, other: Self) -> Self {
        Self(open(why, Some(vec![one.0, other.0])))
    }

    /// Any value.
    #[must_use]
    pub fn any(why: &Unknown) -> Self {
        Self(open(why, None))
    }

    /// A term that JSON already writes: a profile's.
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }

    /// The constant it is, where it is one.
    #[must_use]
    pub fn as_constant(&self) -> Option<(&Json, Option<&str>)> {
        let kind = match under(&self.0, "type").map(|t| &t.kind) {
            Some(Is::Str(kind)) => Some(kind.as_str()),
            _ => None,
        };
        under(&self.0, "const").map(|value| (value, kind))
    }
}

/// How a test compares.
pub enum Op {
    /// Equal; the letter case is exact when left out.
    Eq(Option<Choice<Case>>),
    /// Less.
    Lt,
    /// Less or equal.
    Le,
    /// Greater.
    Gt,
    /// Greater or equal.
    Ge,
    /// Starts with.
    Prefix(Choice<Case>),
    /// Ends with.
    Suffix(Choice<Case>),
    /// Contains.
    Contains(Choice<Case>),
    /// The whole text matches a pattern.
    Glob(Choice<Case>, Wildcards),
    /// Matches a regular expression, with these flags.
    Regex(Choice<Case>, Dialect, &'static str, Span),
    /// Has the value between words, as this tokenizer cuts them.
    Word(Choice<Case>, Choice<&'static str>, WordPart),
    /// Is in the network.
    Cidr,
}

impl Predicate {
    /// Every one of them. A chain of one connective is one list.
    #[must_use]
    pub fn all(of: Vec<Self>) -> Self {
        Self(object(vec![(
            "all",
            list(of.into_iter().map(Value::json).collect()),
        )]))
    }

    /// One of them, or more.
    #[must_use]
    pub fn some_of(of: Vec<Self>) -> Self {
        Self(object(vec![(
            "any",
            list(of.into_iter().map(Value::json).collect()),
        )]))
    }

    /// Not it. An unknown stays unknown.
    #[must_use]
    #[expect(
        clippy::should_implement_trait,
        reason = "named after the node, as every constructor here"
    )]
    pub fn not(of: Self) -> Self {
        Self(object(vec![("not", of.0)]))
    }

    /// False when it is unknown.
    #[must_use]
    pub fn settle(of: Self) -> Self {
        Self(object(vec![("settle", of.0)]))
    }

    /// Always the same.
    #[must_use]
    pub fn literal(of: Truth) -> Self {
        Self(object(vec![("lit", of.json())]))
    }

    /// Whether a term has a value.
    #[must_use]
    pub fn present(of: Term) -> Self {
        Self(object(vec![("present", of.0)]))
    }

    /// The value of a boolean term.
    #[must_use]
    pub fn truth(of: Term) -> Self {
        Self(object(vec![("truth", of.0)]))
    }

    /// Whether an element of a list, called `name` in it, meets a predicate.
    #[must_use]
    pub fn some(of: Term, name: &str, meets: Self) -> Self {
        Self(object(vec![
            ("some", of.0),
            ("as", text(name)),
            ("where", meets.0),
        ]))
    }

    /// Whether every one does.
    #[must_use]
    pub fn every(of: Term, name: &str, meets: Self) -> Self {
        Self(object(vec![
            ("every", of.0),
            ("as", text(name)),
            ("where", meets.0),
        ]))
    }

    /// One value compared with others, and what the test gives when the
    /// comparison is undecided. What else it can say goes in with the methods
    /// below.
    #[must_use]
    pub fn test(of: Term, op: Op, values: Vec<Term>, missing: impl Into<Choice<Truth>>) -> Self {
        let mut keys: Vec<(&str, Json)> = Vec::new();
        let op = match op {
            Op::Eq(case) => {
                keys.extend(case.map(|c| ("case", c.json())));
                "eq"
            }
            Op::Lt => "lt",
            Op::Le => "le",
            Op::Gt => "gt",
            Op::Ge => "ge",
            Op::Cidr => "cidr",
            Op::Prefix(case) => {
                keys.push(("case", case.json()));
                "prefix"
            }
            Op::Suffix(case) => {
                keys.push(("case", case.json()));
                "suffix"
            }
            Op::Contains(case) => {
                keys.push(("case", case.json()));
                "contains"
            }
            Op::Glob(case, wildcards) => {
                keys.push(("case", case.json()));
                keys.push(("wildcards", wildcards.json()));
                "glob"
            }
            Op::Regex(case, dialect, flags, span) => {
                keys.push(("case", case.json()));
                keys.push(("dialect", dialect.json()));
                if !flags.is_empty() {
                    keys.push(("flags", text(flags)));
                }
                keys.push(("span", span.json()));
                "regex"
            }
            Op::Word(case, tokenizer, part) => {
                keys.push(("case", case.json()));
                keys.push(("tokenizer", tokenizer.json()));
                keys.push(("part", part.json()));
                "word"
            }
        };
        let mut members = vec![("test", of.0), ("op", text(op)), ("values", terms(values))];
        members.extend(keys);
        members.push(("missing", missing.into().json()));
        Self(object(members))
    }

    /// The operator is written negated.
    #[must_use]
    pub fn negated(self) -> Self {
        self.with("negated", true)
    }

    /// What the test gives when both sides are missing.
    #[must_use]
    pub fn both_missing(self, gives: impl Into<Choice<Truth>>) -> Self {
        self.with("both_missing", gives.into())
    }

    /// How many of the values must match.
    #[must_use]
    pub fn matching(self, how_many: Quantor) -> Self {
        self.with("match", how_many)
    }

    /// What both sides are converted to first.
    #[must_use]
    pub fn converted(self, to: impl Into<Choice<As>>) -> Self {
        self.with("as", to.into())
    }

    /// What a tested list of several values does.
    #[must_use]
    pub fn elements(self, how: impl Into<Choice<Elements>>) -> Self {
        self.with("elements", how.into())
    }

    /// The query does not write it: who does.
    #[must_use]
    pub fn from(self, who: From) -> Self {
        self.with("from", who)
    }

    /// One of two predicates.
    #[must_use]
    pub fn open(why: &Unknown, one: Self, other: Self) -> Self {
        Self(open(why, Some(vec![one.0, other.0])))
    }

    /// A predicate that JSON already writes: a profile's.
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }
}

/// Why a call is a box.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Why {
    /// "Known, and not computable."
    Closed,
    /// "No definition found."
    Unresolved,
    /// "This implementation does not lower it."
    Unsupported,
    /// "The text is built at run time."
    Dynamic,
}
impl Value for Why {
    fn json(self) -> Json {
        text(match self {
            Self::Closed => "closed",
            Self::Unresolved => "unresolved",
            Self::Unsupported => "unsupported",
            Self::Dynamic => "dynamic",
        })
    }
}

/// An argument of a box.
pub enum Argument {
    /// The whole row.
    Row,
    /// A term.
    Of(Term),
    /// A term the call names.
    Named(String, Term),
}

/// "A part whose answer nobody can compute from the query": the vendor's name
/// for the call, why, and what is known of its answer. What is left `None` is
/// the worst case.
pub struct Boxed {
    /// The vendor's name for the call.
    pub name: String,
    /// Why it is a box.
    pub why: Why,
    /// Its arguments, in the vendor's order.
    pub args: Vec<Argument>,
    /// What its answer depends on.
    pub reads: Option<Depends>,
    /// Whether equal inputs give equal answers.
    pub same_answer: Option<Repeats>,
    /// What it does when it fails.
    pub on_failure: Option<OnFailure>,
}

impl Boxed {
    /// A call of which nothing is known.
    #[must_use]
    pub fn new(name: &str, why: Why, args: Vec<Argument>) -> Self {
        Self {
            name: name.to_owned(),
            why,
            args,
            reads: None,
            same_answer: None,
            on_failure: None,
        }
    }

    fn json(self, node: Option<Vec<Plan>>) -> Json {
        let args = self
            .args
            .into_iter()
            .map(|a| match a {
                Argument::Row => object(vec![("row", boolean(true))]),
                Argument::Of(term) => term.0,
                Argument::Named(name, term) => list(vec![text(&name), term.0]),
            })
            .collect();
        let mut of = Vec::new();
        if let Some(inputs) = node {
            of.push(("node", text("box")));
            of.push(("box", text(&self.name)));
            of.push(("inputs", plans(inputs)));
        } else {
            of.push(("box", text(&self.name)));
        }
        of.push(("args", list(args)));
        of.push(("why", self.why.json()));
        of.extend(self.reads.map(|r| ("reads", r.json())));
        of.extend(self.same_answer.map(|s| ("same_answer", s.json())));
        of.extend(self.on_failure.map(|f| ("on_failure", f.json())));
        object(of)
    }
}

/// An order: its keys.
#[derive(Default)]
pub struct Order(pub Vec<(Term, Choice<Dir>, Choice<Place>)>);
impl Value for Order {
    fn json(self) -> Json {
        list(
            self.0
                .into_iter()
                .map(|(by, dir, missing)| {
                    object(vec![
                        ("by", by.0),
                        ("dir", dir.json()),
                        ("missing", missing.json()),
                    ])
                })
                .collect(),
        )
    }
}

/// What puts rows together, and what a row does that lacks a key.
pub enum Keys<T> {
    /// Nothing: every row is with every other.
    None,
    /// These.
    By(Vec<T>, Choice<MissingKey>, Option<Choice<ListKey>>),
}

impl<T> Keys<T> {
    /// These keys, a list being one value.
    pub fn by(of: Vec<T>, missing: impl Into<Choice<MissingKey>>) -> Self {
        if of.is_empty() {
            Self::None
        } else {
            Self::By(of, missing.into(), None)
        }
    }

    fn put(self, key: &str, node: Plan, json: impl Fn(Vec<T>) -> Json) -> Plan {
        match self {
            Self::None => node.with(key, json(Vec::new())),
            Self::By(of, missing, list) => {
                let node = node.with(key, json(of)).with("missing_key", missing);
                match list {
                    Some(list) => node.with("list_key", list),
                    None => node,
                }
            }
        }
    }
}

/// Which rows of a partition an aggregate of a `window` reads.
pub enum Frame {
    /// All of them.
    All,
    /// From a distance to another; `None` has no limit.
    Rows(Option<i64>, Option<i64>),
}
impl Value for Frame {
    fn json(self) -> Json {
        let edge = |of: Option<i64>| of.map_or_else(|| made(Is::Null), int);
        match self {
            Self::All => text("all"),
            Self::Rows(from, to) => object(vec![("rows", list(vec![edge(from), edge(to)]))]),
        }
    }
}

/// The window a source reads, where the query sets it.
pub enum Reach {
    /// Everything that has arrived.
    All,
    /// From a time, included, to one, excluded.
    Between(Term, Term),
}

/// What a `fill` adds.
pub struct Fill {
    /// The columns whose combinations are filled.
    pub keys: Vec<String>,
    /// The column of the points.
    pub axis: String,
    /// The first point.
    pub from: Term,
    /// The point it ends before.
    pub to: Term,
    /// How far apart the points are, as a bare value.
    pub step: Json,
    /// The columns it sets.
    pub set: Vec<(String, Term)>,
    /// Whether no input still has the points, with no keys.
    pub on_empty: OnEmpty,
}

/// What a `sequence` takes beside its steps.
pub struct Sequence {
    /// The order rows are read in; its first key is a time.
    pub order: Order,
    /// What tied rows do.
    pub ties: Choice<StepTies>,
    /// The longest from the first row to the last, and what one as long does.
    pub within: Option<(Limit<Duration>, Choice<Edge>)>,
    /// Which occurrences are output.
    pub pick: Choice<PickKind>,
    /// What a missing key does, where a step has one.
    pub missing_key: Option<Choice<MissingKey>>,
}

fn plans(of: Vec<Plan>) -> Json {
    list(of.into_iter().map(Value::json).collect())
}

fn node(name: &str, of: Vec<(&str, Json)>) -> Plan {
    let mut members = vec![("node", text(name))];
    members.extend(of);
    Plan(object(members))
}

impl Plan {
    /// A plan that is a module's already.
    #[must_use]
    pub const fn from_json(of: Json) -> Self {
        Self(of)
    }

    /// The events of a source, or of several.
    #[must_use]
    pub fn source(names: &[String]) -> Self {
        // No source has a blank name, and what a vendor reads then is not known:
        // neither other events nor those of the names beside it.
        if names.is_empty() || names.iter().any(String::is_empty) {
            let of = names.iter().map(|n| Argument::Of(Term::text(n))).collect();
            let of = Boxed::new("source", Why::Unresolved, of);
            return Self::boxed(of, Vec::new(), BoxRows::Any);
        }
        let name = match names {
            [one] => text(one),
            _ => list(names.iter().map(|n| text(n)).collect()),
        };
        node("source", vec![("name", name)])
    }

    /// A source reads by another clock.
    #[must_use]
    pub fn clock(self, clock: impl Into<Choice<Clock>>) -> Self {
        self.with("clock", clock.into())
    }

    /// A source reads another window than the run's.
    #[must_use]
    pub fn window_of(self, reach: Reach) -> Self {
        match reach {
            Reach::All => self.with("window", "all"),
            Reach::Between(from, to) => {
                self.with("window", object(vec![("from", from.0), ("to", to.0)]))
            }
        }
    }

    /// A table of the environment.
    #[must_use]
    pub fn reference(name: &str, columns: Vec<String>) -> Self {
        node(
            "reference",
            vec![("name", text(name)), ("columns", names(columns))],
        )
    }

    /// The alerts a rule raised.
    #[must_use]
    pub fn alerts(rule: &str) -> Self {
        node("alerts", vec![("rule", text(rule))])
    }

    /// The rows the query writes.
    #[must_use]
    pub fn values(columns: Vec<String>, rows: Vec<Vec<Term>>) -> Self {
        node(
            "values",
            vec![
                ("columns", names(columns)),
                ("rows", list(rows.into_iter().map(terms).collect())),
            ],
        )
    }

    /// A plan by its name.
    #[must_use]
    pub fn named(plan: &str) -> Self {
        node("ref", vec![("plan", text(plan))])
    }

    /// The rows whose predicate is true.
    #[must_use]
    pub fn filter(self, meets: Predicate) -> Self {
        node("filter", vec![("input", self.0), ("where", meets.0)])
    }

    /// Each row with new columns beside its own.
    #[must_use]
    pub fn map(self, set: Vec<(String, Term)>) -> Self {
        node("map", vec![("input", self.0), ("set", pairs(set))])
    }

    /// Each row with new columns and only these of its own.
    #[must_use]
    pub fn project(self, set: Vec<(String, Term)>, keep: Vec<String>) -> Self {
        self.map(set).with("keep", names(keep))
    }

    /// Each row without some of its columns.
    #[must_use]
    pub fn without(self, drop: Vec<String>) -> Self {
        self.map(Vec::new()).with("drop", names(drop))
    }

    /// A row for each element of its list columns, given as column and new name.
    #[must_use]
    pub fn expand(
        self,
        columns: Vec<(String, String)>,
        missing: impl Into<Choice<DropKeep>>,
        empty: impl Into<Choice<DropKeep>>,
        maps: Maps,
    ) -> Self {
        let columns = columns
            .iter()
            .map(|(of, name)| list(vec![text(of), text(name)]))
            .collect();
        node(
            "expand",
            vec![
                ("input", self.0),
                ("columns", list(columns)),
                ("missing", missing.into().json()),
                ("empty", empty.into().json()),
                ("maps", maps.json()),
            ],
        )
    }

    /// A row for each window that holds its time.
    #[must_use]
    pub fn hop(
        self,
        time: Term,
        size: Limit<Duration>,
        step: Limit<Duration>,
        start: &str,
        end: &str,
    ) -> Self {
        node(
            "hop",
            vec![
                ("input", self.0),
                ("time", time.0),
                ("size", size.json()),
                ("step", step.json()),
                ("as", list(vec![text(start), text(end)])),
            ],
        )
    }

    /// Every row of every table.
    #[must_use]
    pub fn union(of: Vec<Self>) -> Self {
        node("union", vec![("inputs", plans(of))])
    }

    /// A row for each combination of keys. `on_empty` says whether no rows
    /// still give one when there are no keys.
    #[must_use]
    pub fn group(
        self,
        keys: Keys<(String, Term)>,
        aggs: Vec<Aggregate>,
        on_empty: impl Into<Choice<OnEmpty>>,
    ) -> Self {
        let on_empty = matches!(keys, Keys::None).then(|| on_empty.into());
        let of = keys.put("keys", node("group", vec![("input", self.0)]), pairs);
        let of = of.with("aggs", list(aggs.into_iter().map(Value::json).collect()));
        match on_empty {
            Some(on_empty) => of.with("on_empty", on_empty),
            None => of,
        }
    }

    /// A `group` with a limit on its groups, and what those past it do.
    #[must_use]
    pub fn at_most(self, groups: Limit<u32>, past: impl Into<Choice<PastGroups>>) -> Self {
        self.with("max_groups", groups).with("past", past.into())
    }

    /// Each row with aggregates over its frame.
    #[must_use]
    pub fn window(
        self,
        partition: Keys<Term>,
        order: impl Into<Choice<Order>>,
        frame: Frame,
        aggs: Vec<Aggregate>,
    ) -> Self {
        partition
            .put("partition", node("window", vec![("input", self.0)]), terms)
            .with("order", order.into())
            .with("frame", frame)
            .with("aggs", list(aggs.into_iter().map(Value::json).collect()))
    }

    /// Rows that update a state, those output for which `emit` is true.
    #[must_use]
    pub fn scan(
        self,
        partition: Keys<Term>,
        order: impl Into<Choice<Order>>,
        state: Vec<(String, Term)>,
        steps: Vec<(Predicate, Vec<(String, Term)>)>,
        emit: Predicate,
    ) -> Self {
        let steps = steps
            .into_iter()
            .map(|(when, set)| object(vec![("when", when.0), ("set", pairs(set))]))
            .collect();
        partition
            .put("partition", node("scan", vec![("input", self.0)]), terms)
            .with("order", order.into())
            .with("state", pairs(state))
            .with("steps", list(steps))
            .with("emit", emit)
    }

    /// The rows, and one for every point that has none.
    #[must_use]
    pub fn fill(self, of: Fill) -> Self {
        let alone = of.keys.is_empty();
        let plan = node(
            "fill",
            vec![
                ("input", self.0),
                ("keys", names(of.keys)),
                ("axis", text(&of.axis)),
                ("from", of.from.0),
                ("to", of.to.0),
                ("step", of.step),
                ("set", pairs(of.set)),
            ],
        );
        if alone {
            plan.with("on_empty", of.on_empty)
        } else {
            plan
        }
    }

    /// The first rows of each group, in an order. With none the engine picks.
    #[must_use]
    pub fn keep(self, n: Limit<u32>, per: Keys<Term>, order: impl Into<Choice<Order>>) -> Self {
        per.put(
            "per",
            node("keep", vec![("input", self.0), ("n", n.json())]),
            terms,
        )
        .with("order", order.into())
    }

    /// What a `keep` does with the rows past its number.
    #[must_use]
    pub fn past(self, what: impl Into<Choice<PastKeep>>) -> Self {
        self.with("past", what.into())
    }

    /// A `keep` lets every row stay that is tied with the last.
    #[must_use]
    pub fn ties(self, what: KeepTies) -> Self {
        self.with("ties", what)
    }

    /// Pairs of rows with equal keys.
    #[must_use]
    pub fn join(kind: JoinKind, left: Self, right: Self, on: Keys<(Term, Term)>) -> Self {
        on.put(
            "on",
            node(
                "join",
                vec![("kind", kind.json()), ("left", left.0), ("right", right.0)],
            ),
            |of| {
                list(
                    of.into_iter()
                        .map(|(left, right)| list(vec![left.0, right.0]))
                        .collect(),
                )
            },
        )
    }

    /// New names for columns of a join's right side.
    #[must_use]
    pub fn renamed(self, names: Vec<(String, String)>) -> Self {
        self.with(
            "names",
            object(
                names
                    .iter()
                    .map(|(old, new)| (old.as_str(), text(new)))
                    .collect(),
            ),
        )
    }

    /// Whose value stays when a column is on both sides of a join.
    #[must_use]
    pub fn clash(self, whose: impl Into<Choice<Clash>>) -> Self {
        self.with("clash", whose.into())
    }

    /// A row for each time the steps happen in their order.
    #[must_use]
    pub fn sequence(steps: Vec<Step>, of: Sequence) -> Self {
        let plan = node(
            "sequence",
            vec![
                ("steps", list(steps.into_iter().map(Value::json).collect())),
                ("order", of.order.json()),
                ("ties", of.ties.json()),
                ("pick", of.pick.json()),
            ],
        );
        let plan = match of.within {
            Some((within, edge)) => plan.with("within", within).with("edge", edge),
            None => plan.with("within", made(Is::Null)),
        };
        match of.missing_key {
            Some(missing) => plan.with("missing_key", missing),
            None => plan,
        }
    }

    /// The inner plan's rows for each row; with `left`, a row without any stays.
    #[must_use]
    pub fn apply(self, params: Vec<(String, Term)>, plan: Self, left: bool) -> Self {
        node(
            "apply",
            vec![
                ("input", self.0),
                ("params", pairs(params)),
                ("plan", plan.0),
                ("kind", text(if left { "left" } else { "inner" })),
            ],
        )
    }

    /// The most rows an `apply` runs for, and what the others do.
    #[must_use]
    pub fn runs(self, max: Limit<u32>, past: impl Into<Choice<PastApply>>) -> Self {
        self.with("max", max).with("past", past.into())
    }

    /// A plan that is a draft already.
    pub(crate) const fn drafted(of: Json) -> Self {
        Self(of)
    }

    /// A stage nobody can compute, over its inputs.
    #[must_use]
    pub fn boxed(of: Boxed, inputs: Vec<Self>, rows: BoxRows) -> Self {
        Self(of.json(Some(inputs))).with("rows", rows)
    }

    /// The columns a box adds or changes.
    #[must_use]
    pub fn sets(self, columns: Vec<String>) -> Self {
        self.with("sets", names(columns))
    }

    /// The rows, which are also sent elsewhere.
    #[must_use]
    pub fn write(self, target: &str) -> Self {
        node("write", vec![("input", self.0), ("target", text(target))])
    }

    /// The query does not write this filter: who does.
    #[must_use]
    pub fn from(self, who: From) -> Self {
        self.with("from", who)
    }
}

/// Which aggregate, with what the specification requires it to say.
pub enum Agg {
    /// How many rows.
    Rows,
    /// How many values.
    Count(Term),
    /// How many different values.
    Distinct(Term),
    /// The sum.
    Sum(Term),
    /// The mean.
    Avg(Term),
    /// The least.
    Min(Term),
    /// The greatest.
    Max(Term),
    /// The standard deviation, and what one value gives.
    Stdev(Term, Over, OfOne),
    /// The variance.
    Variance(Term, Over, OfOne),
    /// The value that so many percent are at most.
    Percentile(Term, Json, Choice<Method>),
    /// The value of the first row in an order.
    First(Term, Choice<Order>),
    /// Of the last.
    Last(Term, Choice<Order>),
    /// A value the engine picks.
    Any(Term),
    /// The values.
    List(Term),
    /// The values without repeats.
    Set(Term),
    /// A row's place in its partition.
    RowNumber,
    /// Its rank.
    Rank,
    /// The value so many rows before.
    Lag(Term, u32),
    /// So many after.
    Lead(Term, u32),
}

impl Aggregate {
    /// An aggregate and the column it gives.
    #[must_use]
    pub fn new(name: &str, agg: Agg) -> Self {
        let (word, of, more): (&str, Option<Term>, Vec<(&str, Json)>) = match agg {
            Agg::Rows => ("count", None, vec![]),
            Agg::Count(of) => ("count", Some(of), vec![]),
            Agg::Distinct(of) => ("distinct", Some(of), vec![]),
            Agg::Sum(of) => ("sum", Some(of), vec![]),
            Agg::Avg(of) => ("avg", Some(of), vec![]),
            Agg::Min(of) => ("min", Some(of), vec![]),
            Agg::Max(of) => ("max", Some(of), vec![]),
            Agg::Stdev(of, over, one) => (
                "stdev",
                Some(of),
                vec![("over", over.json()), ("one", one.json())],
            ),
            Agg::Variance(of, over, one) => (
                "variance",
                Some(of),
                vec![("over", over.json()), ("one", one.json())],
            ),
            Agg::Percentile(of, p, method) => (
                "percentile",
                Some(of),
                vec![("p", p), ("method", method.json())],
            ),
            Agg::First(of, order) => ("first", Some(of), vec![("order", order.json())]),
            Agg::Last(of, order) => ("last", Some(of), vec![("order", order.json())]),
            Agg::Any(of) => ("any", Some(of), vec![]),
            Agg::List(of) => ("list", Some(of), vec![]),
            Agg::Set(of) => ("set", Some(of), vec![]),
            Agg::RowNumber => ("row_number", None, vec![]),
            Agg::Rank => ("rank", None, vec![]),
            Agg::Lag(of, n) => ("lag", Some(of), vec![("offset", n.json())]),
            Agg::Lead(of, n) => ("lead", Some(of), vec![("offset", n.json())]),
        };
        let mut members = vec![("name", text(name)), ("agg", text(word))];
        members.extend(of.map(|t| ("of", t.0)));
        members.extend(more);
        Self(object(members))
    }

    /// It reads only the rows that meet a predicate.
    #[must_use]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// What its vendor says of an estimate: a key of the specification's and its
    /// value, or nothing at all.
    #[must_use]
    pub fn estimate(self, says: Option<(&str, Json)>) -> Self {
        self.with("estimate", object(says.into_iter().collect()))
    }
}

impl Step {
    /// A step: its name, its rows and their key.
    #[must_use]
    pub fn new(name: &str, input: Plan, by: Vec<Term>) -> Self {
        Self(object(vec![
            ("name", text(name)),
            ("input", input.0),
            ("by", terms(by)),
        ]))
    }

    /// What its row must meet.
    #[must_use]
    pub fn only(self, meets: Predicate) -> Self {
        self.with("where", meets)
    }

    /// No such row may be there.
    #[must_use]
    pub fn forbidden(self) -> Self {
        self.with("forbid", true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_part_keeps_the_first_place_it_is_given() {
        let inner = ByteSpan::new(3, 5);
        let term = Term::field("a", None)
            .at(inner, &[])
            .at(ByteSpan::new(0, 9), &[]);
        let at = under(term.draft(), "at").map(|j| &j.kind);
        assert!(
            matches!(at, Some(Is::List(of)) if matches!(of[0].kind, Is::Int(3)) && matches!(of[1].kind, Is::Int(5)))
        );
    }

    #[test]
    fn a_duration_is_written_in_its_units() {
        assert_eq!(Duration::seconds(5400).text(), "1h30m");
    }
}
