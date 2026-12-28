//! The expressions of `eval` and `where`.
//!
//! Splunk's fields hold texts, and what a comparison compares is said by how
//! its sides are written: a number asks for numbers, a quoted text for texts,
//! and two fields are numbers when both read as one.

mod calls;
mod conditions;
mod lists;
mod numbers;
mod operators;
mod texts;
mod times;

pub(super) use conditions::{matches, pattern};
pub(super) use texts::{groups, swapped};
pub(super) use times::timed;

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::plain::{Called, Expr, Read, Says};
use super::table::{Kind, Table, seconds, whole};
use crate::form::{Argument, Boxed, Constant, Json, Op, Predicate, Term, Why};
use crate::texts::number as parsed;
use crate::words::{As, Truth};
use opentide_mir::Kind as Is;
#[cfg(verus_keep_ghost)]
use opentide_semantics::env::Scope;
#[cfg(verus_keep_ghost)]
use opentide_semantics::json as formal;
#[cfg(verus_keep_ghost)]
use opentide_semantics::meaning::World;
#[cfg(verus_keep_ghost)]
use opentide_semantics::module as means;
#[cfg(verus_keep_ghost)]
use opentide_semantics::number::is_finite;
#[cfg(verus_keep_ghost)]
use opentide_semantics::text::read_number;
#[cfg(verus_keep_ghost)]
use opentide_semantics::value::{Value, column as column_at, one as alone};
#[cfg(verus_keep_ghost)]
use opentide_spec::std_specs::trimmed;
#[cfg(verus_keep_ghost)]
use vstd::float::FloatBitsProperties;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::cast::as_kind;
#[cfg(verus_keep_ghost)]
use crate::form::Value as _;
#[cfg(verus_keep_ghost)]
use crate::made::{each, plainly, put_in, says_term};
#[cfg(verus_keep_ghost)]
use crate::told::{gives, lemma_constant_worth, lemma_plain_gives, lemma_text_worth, worth};

verus! {

/// The one value a test is given, as a list.
pub open spec fn one_value(value: formal::Json) -> formal::Json {
    formal::Json::List(seq![value])
}

/// The test of a term against one other, before anything is added: what is
/// undecided is false.
pub open spec fn base_test(of: formal::Json, op: Op, value: formal::Json) -> formal::Json {
    formal::Json::Object(
        seq![("test"@, of), ("op"@, formal::Json::Str(op.name())), ("values"@, one_value(value))]
            + op.says() + seq![("missing"@, Truth::False.formal())],
    )
}

/// Whether an operator reads texts.
pub open spec fn on_text(op: Op) -> bool {
    op is Prefix || op is Suffix || op is Contains || op is Glob || op is Regex || op is Word
}

/// What [`is`] makes: the test, converted to texts for an operator on texts.
pub open spec fn asks(j: formal::Json, of: formal::Json, op: Op, value: formal::Json) -> bool {
    if on_text(op) {
        put_in(base_test(of, op, value), "as"@, As::Str.formal(), j)
    } else {
        j == base_test(of, op, value)
    }
}

/// The value the module tests: the seconds of a column that is a time.
pub open spec fn as_tested(kind: Kind, v: Value) -> Value {
    if kind is Time {
        as_kind(v, crate::words::Kind::Real, Some(1_000_000_000int))
    } else {
        v
    }
}

/// The number that a text is to [`constant`]: one past every double is none.
pub open spec fn number_of(text: Seq<char>) -> Option<Value> {
    match read_number(text) {
        Some(Value::Real(bits)) if !is_finite(bits) => None,
        of => of,
    }
}

} // verus!

/// A value.
#[verus_verify]
pub(super) struct Val {
    pub term: Term,
    pub kind: Kind,
    /// Whether it may have several values.
    pub list: bool,
    /// Whether it is a field's, whose type nobody wrote.
    pub field: bool,
    /// A number with no digits after its point.
    pub whole: bool,
}

/// What an expression makes: Splunk keeps values and conditions apart.
pub(super) enum Made {
    Value(Val),
    Test(Predicate),
}

#[verus_verify]
impl Val {
    #[verus_spec(r =>
        ensures
            r.term == term && r.kind == kind && !r.list && !r.field && !r.whole,
    )]
    pub(super) fn made(term: Term, kind: Kind) -> Self {
        Self {
            term,
            kind,
            list: false,
            field: false,
            whole: false,
        }
    }

    fn listed(self, list: bool) -> Self {
        Self { list, ..self }
    }
}

#[verus_verify]
impl Val {
    /// It as Splunk's number or text: a time is its seconds.
    #[verus_spec(r =>
        ensures
            forall|w: World, at: Scope, v: Value| #[trigger]
                worth(w, self.term, at, v) ==> worth(w, r, at, as_tested(self.kind, v)),
    )]
    pub(super) fn plain(&self) -> Term {
        let term = self.term.again();
        proof_decl! { let ghost read = term; }
        let timed = matches!(self.kind, Kind::Time);
        let r = if timed { seconds(term) } else { term };
        proof! {
            assert forall|w: World, at: Scope, v: Value| #[trigger]
                worth(w, self.term, at, v) implies worth(w, r, at, as_tested(self.kind, v)) by {
                assert(worth(w, read, at, v));
            }
        }
        r
    }
}

impl Val {
    // unproved(pending #5244)
    fn wants_number(&self) -> bool {
        self.kind == Kind::Num && !self.field
    }

    // unproved(pending #5244)
    fn wants_text(&self) -> bool {
        self.kind == Kind::Str && !self.field
    }

    /// The text it is, where it is one the search writes.
    // unproved(pending #5244)
    pub(super) fn literal(&self) -> Option<&str> {
        match self.term.as_constant() {
            Some((value, None)) => match &value.kind {
                Is::Str(of) => Some(of),
                _ => None,
            },
            _ => None,
        }
    }

    // unproved(pending #5244)
    pub(super) fn integer(&self) -> Option<i64> {
        match self.term.as_constant() {
            Some((value, None)) => match value.kind {
                Is::Int(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }
}

impl From<Val> for Made {
    fn from(of: Val) -> Self {
        Self::Value(of)
    }
}

/// An undecided comparison is false, in both grammars, but for an order that
/// `search` negates. A pattern reads a number as its text, which every field
/// of Splunk is.
#[verus_spec(r =>
    ensures
        asks(r.formal(), of.formal(), op, value.formal()),
)]
pub(super) fn is(of: Term, op: Op, value: Term) -> Predicate {
    let on_text = matches!(
        op,
        Op::Prefix(_)
            | Op::Suffix(_)
            | Op::Contains(_)
            | Op::Glob(..)
            | Op::Regex(..)
            | Op::Word(..)
    );
    proof_decl! { let ghost (tested, given) = (of.formal(), value.formal()); }
    let values = vec![value];
    proof! { assert(each(values@)->List_0 =~= seq![given]); }
    let test = Predicate::test(of, op, values, Truth::False);
    proof! { assert(each(values@) == one_value(given)); }
    if on_text {
        test.converted(As::Str)
    } else {
        test
    }
}

/// How deep one expression may nest: a module has 64 levels, and the plan
/// around the expression some of them.
const DEEP: usize = 36;

// unproved(pending #5244)
fn levels(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(levels).max().unwrap_or(0),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| levels(v)).max().unwrap_or(0),
        _ => 0,
    }
}

// unproved(pending #5244)
fn parts(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(parts).sum::<usize>(),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| parts(v)).sum::<usize>(),
        _ => 1,
    }
}

#[verus_verify]
impl Lowering<'_> {
    /// A field.
    #[verus_spec(r =>
        ensures
            r.field && !r.whole,
            r.kind == meaning::known_of(table.layout(self.elements()), name@).kind,
            r.list == meaning::known_of(table.layout(self.elements()), name@).list,
            forall|on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(*table, on, w, at) ==> worth(w, r.term, at, meaning::field(on, name@)),
    )]
    pub(super) fn field(&self, name: &str, table: &Table) -> Val {
        #[expect(clippy::collapsible_if, reason = "Verus takes no `let` in a condition")]
        if let Some((list, element)) = &self.element {
            if list.as_str() == name {
                let term = Term::element(element);
                proof! {
                    assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                        self.fits(*table, on, w, at) implies worth(w, term, at, meaning::field(on, name@)) by {
                        assert(on.cols.elements.contains_key(name@));
                        let v = meaning::field(on, name@);
                        assert(v == at.elements[element@]);
                        assert forall|x: means::Term| #[trigger] says_term(term.formal(), x) implies gives(w, x, at, v) by {
                            lemma_plain_gives(w, x, at, v);
                        }
                    }
                }
                return Val {
                    field: true,
                    ..Val::made(term, Kind::Text)
                };
            }
        }
        let column = table.column(name);
        let term = table.read(name);
        proof! {
            assert forall|on: meaning::On, w: World, at: Scope| #[trigger]
                self.fits(*table, on, w, at) implies worth(w, term, at, meaning::field(on, name@)) by {
                assert(!on.cols.elements.contains_key(name@));
                let place = meaning::place_of(table.layout(Map::empty()), name@);
                assert(meaning::place_of(on.cols, name@) == place);
                assert(worth(w, term, at, alone(column_at(Value::Map(at.row), place))));
            }
        }
        Val {
            term,
            kind: column.kind,
            list: column.list,
            field: true,
            whole: false,
        }
    }
}

impl Lowering<'_> {
    /// The box of a part this does not lower.
    // unproved(pending #5244)
    fn unknown(&self, of: &Expr, table: &Table) -> Val {
        let (name, args) = match &of.says {
            Says::Unread(name, reads) => (name.clone(), self.read_by(reads, table)),
            says => {
                // A box is called by what its part begins with.
                let name = match says {
                    Says::Chain(first, _) | Says::Like(first, _) => {
                        self.written(first).to_lowercase()
                    }
                    Says::Call(name, _) => name.clone(),
                    _ => self.written(of).to_lowercase(),
                };
                (name, self.read_by(&reads(of), table))
            }
        };
        Val::made(
            Term::boxed(Boxed::new(&name, Why::Unsupported, args)),
            Kind::Text,
        )
        .listed(true)
    }

    /// A part as the text that was read writes it, parentheses and all.
    // unproved(pending #5244)
    fn written(&self, of: &Expr) -> &str {
        let written = self.read.get(of.read.0..of.read.1);
        written.unwrap_or_default().trim()
    }

    /// The fields a part reads, for the arguments of its box.
    // unproved(pending #5244)
    fn read_by(&self, reads: &[Read], table: &Table) -> Vec<Argument> {
        let mut args = Vec::new();
        let mut names: Vec<&str> = Vec::new();
        for read in reads {
            match read {
                Read::Name(name) if !names.contains(&name.as_str()) => {
                    args.push(Argument::Of(self.field(name, table).term));
                    names.push(name);
                }
                Read::Name(_) => {}
                // A name in single quotes is a text in a box, quotes and all.
                Read::Field(name) => args.push(Argument::Of(Term::text(&format!("'{name}'")))),
                Read::Text(text) => args.push(Argument::Of(Term::text(text))),
            }
        }
        if args.len() > 200 {
            return vec![Argument::Row];
        }
        args
    }

    /// An expression as a condition, with the shape it is written in.
    // unproved(pending #5244)
    pub(super) fn test(&mut self, of: &Expr, table: &Table) -> Predicate {
        let made = match &of.says {
            Says::All(all) => Predicate::all(all.iter().map(|c| self.test(c, table)).collect()),
            Says::Any(any) => Predicate::some_of(any.iter().map(|c| self.test(c, table)).collect()),
            Says::Not(one) => {
                self.negated = !self.negated;
                let one = self.test(one, table);
                self.negated = !self.negated;
                Predicate::not(Predicate::settle(one))
            }
            Says::Xor(a, b) => {
                let a = Term::bool(Predicate::settle(self.test(a, table)));
                let b = Term::bool(Predicate::settle(self.test(b, table)));
                let made = is(a, Op::Eq(None), b).negated();
                if levels(made.draft()) > DEEP {
                    let unknown = Boxed::new("xor", Why::Unsupported, vec![Argument::Row]);
                    Predicate::truth(Term::boxed(unknown).at(of.at.span, &of.at.via))
                } else {
                    made
                }
            }
            _ => self.expression_test(of, table),
        };
        made.at(of.at.span, &of.at.via)
    }

    /// What is no connective, as a condition.
    // unproved(pending #5244)
    fn expression_test(&mut self, of: &Expr, table: &Table) -> Predicate {
        match self.made(of, table) {
            Made::Test(test) => test,
            // `where x` is an error in Splunk, unless what it calls is not
            // known here.
            Made::Value(value) => Predicate::truth(value.term.at(of.at.span, &of.at.via)),
        }
    }

    /// An expression as a value.
    // unproved(pending #5244)
    pub(super) fn value(&mut self, of: &Expr, table: &Table) -> Val {
        let (span, via) = (of.outer.span, &of.outer.via);
        match self.made(of, table) {
            Made::Value(value) => Val {
                term: value.term.at(span, via),
                ..value
            },
            // "Fields cannot be assigned a boolean result."
            Made::Test(test) => Val::made(Term::bool(test).at(span, via), Kind::Text),
        }
    }

    /// An expression with a sign before it.
    // unproved(pending #5244)
    fn unary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Minus(inner) => {
                let value = self.value(inner, table);
                if let Some(n) = value.integer() {
                    return Val {
                        whole: true,
                        ..Val::made(whole(n.saturating_neg()), Kind::Num)
                    }
                    .into();
                }
                self.arithmetic("subtract", constant("0"), value).into()
            }
            Says::Plus(inner) => {
                let value = self.value(inner, table);
                self.arithmetic("add", constant("0"), value).into()
            }
            _ => Made::Test(self.test(of, table)),
        }
    }

    /// Operands with operators between them, and the comparisons. It and
    /// `unary` are apart from `made` to keep each frame of the descent small.
    // unproved(pending #5244)
    fn binary(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Chain(first, rest) => {
                let mut value = self.value(first, table);
                for (join, side) in rest {
                    let right = self.value(side, table);
                    value = self.operate(*join, value, right);
                    let made = value.term.draft();
                    if parts(made) > 20_000 || levels(made) > DEEP {
                        return self.unknown(of, table).into();
                    }
                }
                value.into()
            }
            Says::Among(tested, values) => {
                let tested = self.value(tested, table);
                let values = values.iter().map(|v| self.value(v, table)).collect();
                Made::Test(self.one_of(&tested, values))
            }
            Says::AmongMacro(tested, called) => {
                let tested = self.value(tested, table);
                let args = vec![Argument::Of(tested.term), Argument::Row];
                Made::Test(self.unsure(macro_box(called, args)))
            }
            Says::Like(tested, pattern) => {
                let tested = self.value(tested, table);
                let pattern = self.value(pattern, table);
                self.like(&tested, &pattern)
                    .map_or_else(|| self.unknown(of, table).into(), Made::Test)
            }
            Says::Compare(sign, written, left, right) => {
                let tested = self.value(left, table);
                let value = self.value(right, table);
                Made::Test(self.compare(*sign, &tested, value).written(written))
            }
            _ => self.unknown(of, table).into(),
        }
    }

    // unproved(pending #5244)
    pub(super) fn made(&mut self, of: &Expr, table: &Table) -> Made {
        match &of.says {
            Says::Name(name) => self.names(name, table).into(),
            Says::Number(number) => constant(number).into(),
            Says::Field(name) => self.field(name, table).into(),
            Says::Text(text) => Val::made(Term::text(text), Kind::Str).into(),
            Says::All(_) | Says::Any(_) | Says::Xor(..) | Says::Not(_) => {
                Made::Test(self.test(of, table))
            }
            Says::Minus(_) | Says::Plus(_) => self.unary(of, table),
            Says::Chain(..)
            | Says::Among(..)
            | Says::AmongMacro(..)
            | Says::Like(..)
            | Says::Compare(..) => self.binary(of, table),
            Says::Call(name, args) => self.call(name, args, of, table),
            Says::Macro(called) => {
                let of = macro_box(called, vec![Argument::Row]);
                Val::made(Term::boxed(of), Kind::Text).listed(true).into()
            }
            Says::Unread(..) => self.unknown(of, table).into(),
        }
    }

    /// A name without quotes, in which a point puts two fields together.
    // unproved(pending #5244)
    fn names(&self, of: &str, table: &Table) -> Val {
        let several = of.contains('.') && of.split('.').all(|p| !p.is_empty());
        if !several {
            return self.field(of, table);
        }
        let of = of
            .split('.')
            .map(|part| {
                if part.bytes().all(|b| b.is_ascii_digit()) {
                    Term::text(part)
                } else {
                    self.field(part, table).plain()
                }
            })
            .collect();
        Val::made(Term::call("concat", of), Kind::Str)
    }
}

// unproved(pending #5244)
const fn plain_kind(of: Kind) -> Kind {
    match of {
        Kind::Time => Kind::Num,
        kind => kind,
    }
}

/// A number the search writes.
#[verus_spec(r =>
    ensures
        !r.field && !r.list,
        match number_of(trimmed(of@)) {
            Some(v) => r.kind == Kind::Num && r.whole == (v is Int)
                && forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, v),
            None => r.kind == Kind::Str && !r.whole
                && forall|w: World, at: Scope| #[trigger] worth(w, r.term, at, Value::Str(trimmed(of@))),
        },
)]
pub(super) fn constant(of: &str) -> Val {
    let of = of.trim();
    match parsed::number(of) {
        Some(parsed::Number::Whole(n)) => {
            let term = whole(n);
            Val {
                whole: true,
                ..Val::made(term, Kind::Num)
            }
        }
        Some(parsed::Number::Real(bits)) => {
            let double = Constant::Real(parsed::double(bits));
            proof_decl! { let ghost says = double; }
            let term = Term::constant(double);
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, Value::Real(bits)) by {
                    lemma_constant_worth(w, says, term, at);
                }
            }
            Val::made(term, Kind::Num)
        }
        None => {
            let term = Term::text(of);
            proof! {
                assert forall|w: World, at: Scope| #[trigger] worth(w, term, at, Value::Str(of@)) by {
                    lemma_text_worth(w, term, at, of@);
                }
            }
            Val::made(term, Kind::Str)
        }
    }
}

/// The names and literals of an expression, in the order they are written. A
/// function's own name is none, and nor are `true` and `false`.
// unproved(pending #5244)
fn reads(of: &Expr) -> Vec<Read> {
    let mut found = Vec::new();
    let mut todo = vec![of];
    while let Some(one) = todo.pop() {
        match &one.says {
            Says::All(all) | Says::Any(all) | Says::Call(_, all) => todo.extend(all.iter().rev()),
            Says::Xor(a, b) | Says::Compare(_, _, a, b) | Says::Like(a, b) => {
                todo.extend([&**b, &**a]);
            }
            Says::Not(a) | Says::Minus(a) | Says::Plus(a) | Says::AmongMacro(a, _) => todo.push(a),
            Says::Among(tested, values) => {
                todo.extend(values.iter().rev());
                todo.push(tested);
            }
            Says::Chain(first, rest) => {
                todo.extend(rest.iter().rev().map(|(_, side)| side));
                todo.push(first);
            }
            Says::Name(name) => {
                if !matches!(name.as_str(), "true" | "false" | "TRUE" | "FALSE") {
                    found.push(Read::Name(name.clone()));
                }
            }
            Says::Field(name) => found.push(Read::Field(name.clone())),
            Says::Number(written) | Says::Text(written) => {
                found.push(Read::Text(written.clone()));
            }
            Says::Macro(_) => {}
            Says::Unread(_, reads) => found.extend(reads.iter().map(again)),
        }
    }
    found
}

// unproved(pending #5244)
fn again(of: &Read) -> Read {
    match of {
        Read::Name(name) => Read::Name(name.clone()),
        Read::Field(name) => Read::Field(name.clone()),
        Read::Text(text) => Read::Text(text.clone()),
    }
}

/// A macro nobody gave: a box of its name between backticks, over `args` and what the
/// call gives it.
#[verus_spec(r =>
    ensures
        r.name@ == "`"@ + of.name@ + "`"@,
        r.args@.len() == args@.len() + if of.given is Some {
            1int
        } else {
            0int
        },
        forall|k: int| 0 <= k < args@.len() ==> #[trigger] r.args@[k] == args@[k],
        of.given matches Some(given) ==> (r.args@.last() matches Argument::Of(t) && plainly(
            t.formal(),
        ) && forall|w: World, s: Scope|
            #[trigger] worth(w, t, s, Value::Str(given@))),
)]
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        clippy::single_char_add_str,
        reason = "a text is added, which has a contract"
    )
)]
pub(super) fn macro_box(of: &Called, mut args: Vec<Argument>) -> Boxed {
    if let Some(given) = &of.given {
        let text = Term::text(given);
        proof! {
            assert forall|w: World, s: Scope| #[trigger] worth(w, text, s, Value::Str(given@)) by {
                lemma_text_worth(w, text, s, given@);
            }
        }
        args.push(Argument::Of(text));
    }
    let mut name = "`".to_owned();
    name.push_str(&of.name);
    name.push_str("`");
    Boxed::new(&name, Why::Unresolved, args)
}
