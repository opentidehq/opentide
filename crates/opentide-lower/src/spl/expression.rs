//! The expressions of `eval` and `where`.
//!
//! Splunk's fields hold texts, and what a comparison compares is said by how
//! its sides are written: a number asks for numbers, a quoted text for texts,
//! and two fields are numbers when both read as one.

use super::Lowering;
#[cfg(verus_keep_ghost)]
use super::meaning;
use super::plain::{Called, Expr, Join, Read, Says, Sign};
use super::table::{Kind, Table, element, full, number, seconds, whole};
use super::time;
use crate::form::{Argument, Boxed, Choice, Constant, Json, Op, Predicate, Term, Why, under};
use crate::profile::{Given, Lowers, Row};
use crate::texts::number as numbers;
use crate::words::{As, Case, Dialect, Elements, Span, Truth, Wildcards};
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

/// A pattern without a leading `(?i)`, and the letter case that says.
// unproved(pending #5244)
pub(super) fn pattern(of: &str) -> (&str, Case) {
    of.strip_prefix("(?i)")
        .map_or((of, Case::Exact), |rest| (rest, Case::Simple))
}

/// Whether a text matches a regular expression somewhere, as `match` and
/// `regex` ask.
// unproved(pending #5244)
pub(super) fn matches(of: Term, regex: &str) -> Predicate {
    let (regex, case) = pattern(regex);
    is(
        of,
        Op::Regex(Choice::of(case), Dialect::Pcre, "", Span::Part),
        Term::text(regex),
    )
}

/// `\1` as the module writes a group, and a dollar sign as it writes one.
// unproved(pending #5244)
pub(super) fn groups(of: &str) -> String {
    let mut out = String::new();
    let mut rest = of.chars().peekable();
    while let Some(c) = rest.next() {
        match (c, rest.peek().copied()) {
            ('$', _) => out.push_str("$$"),
            ('\\', Some(digit)) if digit.is_ascii_digit() => {
                out.push_str("${");
                out.push(digit);
                out.push('}');
                rest.next();
            }
            _ => out.push(c),
        }
    }
    out
}

/// A `%` that two hexadecimal digits do not follow.
const BROKEN: &str = "%([^0-9A-Fa-f]|[0-9A-Fa-f][^0-9A-Fa-f]|[0-9A-Fa-f]?$)";

/// How large a term may be to be written twice.
const TWICE: usize = 400;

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

    // unproved(pending #5244)
    fn operate(&mut self, join: Join, left: Val, right: Val) -> Val {
        let concat =
            |left: &Val, right: &Val| Term::call("concat", vec![left.plain(), right.plain()]);
        match join {
            Join::Point => Val::made(concat(&left, &right), Kind::Str),
            Join::Plus => {
                let numeric = |v: &Val| matches!(v.kind, Kind::Num | Kind::Time);
                if numeric(&left) && numeric(&right) {
                    self.arithmetic("add", left, right)
                } else if numeric(&left) || numeric(&right) {
                    // A number and what is none give nothing.
                    self.arithmetic("add", left, right)
                } else if left.wants_text() || right.wants_text() {
                    Val::made(concat(&left, &right), Kind::Str)
                } else if parts(left.term.draft()) + parts(right.term.draft()) > TWICE {
                    Val::made(
                        Term::boxed(Boxed::new(
                            "+",
                            Why::Unsupported,
                            vec![Argument::Of(left.plain()), Argument::Of(right.plain())],
                        )),
                        Kind::Text,
                    )
                } else {
                    // Two numbers are added, and anything else is put together.
                    let texts = concat(&left, &right);
                    let sum = self.arithmetic("add", left, right);
                    let either = Term::call("coalesce", vec![sum.plain(), texts]);
                    Val::made(either, Kind::Text)
                }
            }
            Join::Minus => self.arithmetic("subtract", left, right),
            Join::Times => self.arithmetic("multiply", left, right),
            Join::Over => self.arithmetic("divide", left, right),
            Join::Modulo => self.arithmetic("modulo", left, right),
        }
    }

    // unproved(pending #5244)
    fn arithmetic(&mut self, what: &str, left: Val, right: Val) -> Val {
        let add = matches!(what, "add" | "subtract");
        match (left.kind, right.kind) {
            (Kind::Time, Kind::Time) if what == "subtract" => {
                let between = Term::call(what, vec![left.term, right.term]);
                return Val::made(seconds(between), Kind::Num);
            }
            (Kind::Time, Kind::Num) if add => {
                let by = match right.integer() {
                    Some(n) => time::length(n),
                    None => time::lasting(right.term),
                };
                return Val::made(Term::call(what, vec![left.term, by]), Kind::Time);
            }
            (Kind::Num, Kind::Time) if what == "add" => {
                return self.arithmetic(what, right, left);
            }
            _ => {}
        }
        // A time has whole seconds here, or as many digits as it needs.
        let exact = |v: &Val| v.whole || v.kind == Kind::Time;
        if !(exact(&left) && exact(&right)) {
            self.digits();
        }
        let of = Term::call(what, vec![left.plain(), right.plain()]);
        let of = match what {
            "divide" => of.with("result", "real"),
            "modulo" => of.with("result", "floor"),
            _ => of,
        };
        Val {
            whole: left.whole && right.whole && what != "divide",
            ..Val::made(of, Kind::Num)
        }
    }

    /// Two values compared.
    // unproved(pending #5244)
    pub(super) fn compare(&mut self, sign: Sign, left: &Val, right: Val) -> Predicate {
        let not = sign == Sign::Ne;
        let equal = not || sign == Sign::Eq;
        let op = || match sign {
            Sign::Lt => Op::Lt,
            Sign::Le => Op::Le,
            Sign::Gt => Op::Gt,
            Sign::Ge => Op::Ge,
            Sign::Eq | Sign::Ne => Op::Eq(None),
        };
        let negated = |p: Predicate| if not { p.negated() } else { p };
        if left.kind == Kind::Time && right.kind == Kind::Time {
            return negated(is(left.term.again(), op(), right.term));
        }
        let timed = left.kind == Kind::Time || right.kind == Kind::Time;
        if left.wants_text() || right.wants_text() {
            let how = if equal {
                Elements::Any
            } else {
                Elements::Single
            };
            let of = is(left.plain(), op(), right.plain()).converted(As::Str);
            return negated(of.elements(how));
        }
        if timed || left.wants_number() || right.wants_number() {
            let of = is(left.plain(), op(), right.plain()).converted(As::Number);
            return negated(of.elements(Elements::Single));
        }
        let of = |how: Elements| {
            is(left.plain(), op(), right.plain())
                .converted(As::Auto)
                .elements(how)
        };
        if !equal {
            return of(Elements::Single);
        }
        if !(left.list && right.list) {
            return negated(of(Elements::Any));
        }
        // One value is equal to a list that has it; two lists, when they are the
        // same.
        let several = |v: &Val| is(Term::call("size", vec![v.plain()]), Op::Gt, whole(1));
        let both = Predicate::all(vec![several(left), several(&right)]);
        let same = Term::bool(negated(
            is(left.plain(), Op::Eq(None), right.plain()).elements(Elements::Whole),
        ));
        let shared = Term::bool(negated(of(Elements::Any)));
        Predicate::truth(Term::choose(vec![(both, same)], Some(shared)))
    }

    /// `x IN (a, b)`, which is `x=a OR x=b`: one test where its values are of one
    /// type.
    // unproved(pending #5244)
    fn one_of(&mut self, tested: &Val, values: Vec<Val>) -> Predicate {
        let texts = values.iter().all(Val::wants_text);
        let numbers = values.iter().all(|v| v.integer().is_some());
        if texts && tested.kind != Kind::Time {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Str);
        }
        if numbers {
            let values = values.into_iter().map(|v| v.term).collect();
            return Predicate::test(tested.plain(), Op::Eq(None), values, Truth::False)
                .converted(As::Number)
                .elements(Elements::Single);
        }
        let of = values
            .into_iter()
            .map(|v| self.compare(Sign::Eq, tested, v))
            .collect();
        Predicate::some_of(of)
    }

    // unproved(pending #5244)
    fn like(&self, tested: &Val, pattern: &Val) -> Option<Predicate> {
        // A backslash escapes nothing here, as it would in the module.
        let written = pattern.literal()?.replace('\\', "\\\\");
        Some(is(
            tested.plain(),
            Op::Glob(Choice::of(Case::Exact), Wildcards::Sql),
            Term::text(&written),
        ))
    }

    /// A call of a function, `of` being the whole of it.
    // unproved(pending #5244)
    fn call(&mut self, name: &str, args: &[Expr], of: &Expr, table: &Table) -> Made {
        let profile = self.session.profile;
        let made = match profile.row("eval", name) {
            Some(row) => match &row.lowers {
                Lowers::Code(_) => self.coded(name, args, table),
                Lowers::Term(_) | Lowers::Test(_) => self.filled(name, row, args, table),
                Lowers::Box(_) | Lowers::Nothing(_) => None,
            },
            None => None,
        };
        if let Some(made) = made {
            return match &made {
                Made::Value(value) if levels(value.term.draft()) > DEEP => {
                    self.unknown(of, table).into()
                }
                _ => made,
            };
        }
        let args = args
            .iter()
            .map(|a| match self.made(a, table) {
                Made::Value(v) => Argument::Of(v.plain()),
                Made::Test(t) => Argument::Of(Term::bool(t)),
            })
            .collect();
        let boxed = self.boxed("eval", name, args);
        let row = profile.row("eval", name);
        if row.is_some_and(|r| r.gives.as_deref() == Some("bool")) {
            return Made::Test(self.unsure(boxed));
        }
        Val::made(Term::boxed(boxed), Kind::Text)
            .listed(true)
            .into()
    }

    /// A row whose expression is in the profile.
    // unproved(pending #5244)
    fn filled(&mut self, name: &str, row: &Row, args: &[Expr], table: &Table) -> Option<Made> {
        // A row that splices in all it is given would make a call of nothing.
        if args.is_empty() && matches!(name, "coalesce" | "mvappend") {
            return None;
        }
        let mut given = Vec::with_capacity(args.len());
        let mut kinds = Vec::with_capacity(args.len());
        let mut lists = false;
        for (i, arg) in args.iter().enumerate() {
            let takes = row.takes.get(i).or(row.takes.last()).map_or("any", |t| t);
            if takes == "test" {
                given.push(Given {
                    term: Term::constant(Constant::Missing),
                    test: Some(self.test(arg, table)),
                });
                continue;
            }
            let value = self.value(arg, table);
            lists |= value.list;
            kinds.push(value.kind);
            let term = match takes {
                "time" if value.kind != Kind::Time => super::table::moment(value.term),
                "time" => value.term,
                _ => value.plain(),
            };
            given.push(Given { term, test: None });
        }
        let filled = row.fill(&given)?;
        if matches!(row.lowers, Lowers::Test(_)) {
            return Some(Made::Test(Predicate::from_json(filled)));
        }
        if matches!(name, "sqrt" | "ln") {
            self.digits();
        }
        let of = Term::from_json(filled);
        Some(
            match row.gives.as_deref() {
                Some("number") => Val::made(of, Kind::Num),
                Some("count") => Val {
                    whole: true,
                    ..Val::made(of, Kind::Num)
                },
                Some("time") => Val::made(of, Kind::Time),
                Some("list") => Val::made(of, Kind::Text).listed(true),
                Some("each") => Val::made(of, Kind::Str).listed(lists),
                Some("any") => {
                    let one = kinds.first().copied();
                    let same = one.filter(|k| kinds.iter().all(|other| other == k));
                    let kind = match same {
                        Some(Kind::Num) => Kind::Num,
                        Some(Kind::Str) => Kind::Str,
                        _ => Kind::Text,
                    };
                    Val::made(of, kind).listed(lists)
                }
                _ => Val::made(of, Kind::Str),
            }
            .into(),
        )
    }

    /// The answer of a function does not depend on this argument. In a macro its
    /// place is that of the whole call, which has other parts: nothing is said.
    // unproved(pending #5244)
    fn needless(&mut self, of: &Expr, because: &'static str) {
        if of.outer.via.is_empty() {
            self.session.leave_out(of.outer.span, because);
        }
    }

    // unproved(pending #5244)
    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn coded(&mut self, name: &str, args: &[Expr], table: &Table) -> Option<Made> {
        let list = |of: Term| Val::made(full(of), Kind::Text).listed(true);
        let made: Made = match (name, args) {
            ("case", _) if args.len().is_multiple_of(2) && !args.is_empty() => {
                self.cases(args, table, false).into()
            }
            ("validate", _) if args.len().is_multiple_of(2) && !args.is_empty() => {
                self.cases(args, table, true).into()
            }
            ("nullif", [a, b]) => {
                let a = self.value(a, table);
                let b = self.value(b, table);
                let same = self.compare(Sign::Eq, &a, b);
                let none = Term::constant(Constant::Missing);
                let of = Term::choose(vec![(same, none)], Some(a.plain()));
                Val::made(of, plain_kind(a.kind)).listed(a.list).into()
            }
            ("cidrmatch", [net, ip]) => {
                let net = self.value(net, table);
                if net.literal().is_some_and(|n| !n.contains('/')) {
                    self.needless(ip, "no address is in what is no network");
                    return Some(Made::Test(Predicate::literal(Truth::False)));
                }
                net.literal()?;
                let ip = self.value(ip, table);
                Made::Test(is(ip.plain(), Op::Cidr, net.term).elements(Elements::Single))
            }
            ("match", [of, regex]) => {
                let of = self.value(of, table);
                let regex = self.value(regex, table);
                Made::Test(matches(of.plain(), regex.literal()?))
            }
            ("like", [of, pattern]) => {
                let of = self.value(of, table);
                let pattern = self.value(pattern, table);
                Made::Test(self.like(&of, &pattern)?)
            }
            ("in", [of, values @ ..]) if !values.is_empty() => {
                let of = self.value(of, table);
                let values = values.iter().map(|v| self.value(v, table)).collect();
                Made::Test(self.one_of(&of, values))
            }
            ("isnum" | "isstr" | "isint", [of]) => {
                let made = self.value(of, table);
                let test = typed(name, &made)?;
                if under(test.draft(), "lit").is_some() {
                    self.needless(of, "what is no field has one type, whatever it says");
                }
                Made::Test(test)
            }
            ("urldecode", [of]) => {
                // What is broken stays and the rest is decoded, which no
                // function of the module does.
                let of = self.value(of, table).plain();
                let broken = matches(of.again(), BROKEN);
                let stays = self.boxed("eval", name, vec![Argument::Of(of.again())]);
                let decoded = Term::call("url_decode", vec![of])
                    .with("plus", "space")
                    .with("on_fail", "missing");
                let of = Term::choose(vec![(broken, Term::boxed(stays))], Some(decoded));
                Val::made(of, Kind::Str).into()
            }
            ("trim" | "ltrim" | "rtrim", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let chars = match rest {
                    [chars] => self.value(chars, table).literal()?.to_owned(),
                    _ => " \t".to_owned(),
                };
                let side = match name {
                    "ltrim" => "start",
                    "rtrim" => "end",
                    _ => "both",
                };
                let term = Term::call("trim", vec![of.plain()])
                    .with("chars", chars.as_str())
                    .with("side", side)
                    .with("lists", "each");
                Val::made(term, Kind::Str).listed(of.list).into()
            }
            ("substr", [of, start, rest @ ..]) if rest.len() < 2 => {
                let start = self.value(start, table).integer()?;
                let many = match rest {
                    [many] => Some(self.value(many, table).integer()?),
                    _ => None,
                };
                if many.is_some_and(|n| n < 0) {
                    self.needless(of, "a negative length gives null, whatever the text is");
                }
                let of = self.value(of, table);
                Val::made(cut(&of.plain(), start, many), Kind::Str).into()
            }
            ("replace", [of, what, new]) => {
                let of = self.value(of, table);
                let what = self.value(what, table);
                let new = self.value(new, table);
                let term = swapped(of.plain(), what.literal()?, &groups(new.literal()?), false);
                Val::made(term, Kind::Str).into()
            }
            ("split", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table);
                if by.literal()?.is_empty() {
                    return None;
                }
                let cut = Term::call("split", vec![of.plain(), by.term]);
                let any = is(of.plain(), Op::Eq(None), Term::text("")).negated();
                Val::made(Term::choose(vec![(any, cut)], None), Kind::Text)
                    .listed(true)
                    .into()
            }
            ("mvindex", [of, at]) => {
                let of = self.value(of, table);
                let at = self.value(at, table).integer()?;
                Val::made(element(of.plain(), at), of.kind_of_one()).into()
            }
            ("mvindex", [of, from, to]) => {
                let of = self.value(of, table);
                let from = self.value(from, table).integer()?;
                let to = self.value(to, table).integer()?;
                list(piece(&of.plain(), from, to)?).into()
            }
            ("mvjoin", [of, by]) => {
                let of = self.value(of, table);
                let by = self.value(by, table);
                Val::made(Term::call("join", vec![of.plain(), by.plain()]), Kind::Str).into()
            }
            ("mvfilter", [test]) => {
                let (name, of) = self.only_field(test, table)?;
                let inner = self.element.replace((name, "it".to_owned()));
                let test = self.test(test, table);
                self.element = inner;
                let of = Term::call("list_filter", vec![of.plain()])
                    .with("as", "it")
                    .with("where", test);
                list(of).into()
            }
            ("mvmap", [field, each]) => {
                // The element is read by the name, with quotes or without.
                let (Says::Name(name) | Says::Field(name)) = &field.says else {
                    return None;
                };
                let of = self.value(field, table);
                if !of.field {
                    return None;
                }
                let inner = self.element.replace((name.clone(), "it".to_owned()));
                let each = self.value(each, table);
                self.element = inner;
                let of = Term::call("list_map", vec![of.plain()])
                    .with("as", "it")
                    .with("do", each.plain());
                list(of).into()
            }
            ("mvfind", [of, regex]) => {
                let of = self.value(of, table);
                let regex = self.value(regex, table);
                let hit = Term::bool(matches(Term::element("it"), regex.literal()?));
                let hits = Term::call("list_map", vec![of.plain()])
                    .with("as", "it")
                    .with("do", hit);
                let first = Term::constant(Constant::Bool(true));
                Val {
                    whole: true,
                    ..Val::made(Term::call("index_of", vec![hits, first]), Kind::Num)
                }
                .into()
            }
            ("mvzip", [a, b, rest @ ..]) if rest.len() < 2 => {
                let a = self.value(a, table);
                let b = self.value(b, table);
                let by = match rest {
                    [by] => self.value(by, table).literal()?.to_owned(),
                    _ => ",".to_owned(),
                };
                let pairs = Term::call("list_zip", vec![a.plain(), b.plain()]);
                let one = Term::call("join", vec![Term::element("it"), Term::text(&by)]);
                let of = Term::call("list_map", vec![pairs])
                    .with("as", "it")
                    .with("do", one);
                Val::made(of, Kind::Text).listed(true).into()
            }
            ("tonumber", [of]) => {
                let of = self.value(of, table);
                Val::made(number(of.plain()), Kind::Num).into()
            }
            ("tostring", [of]) => match self.made(of, table) {
                Made::Test(_) => return None,
                Made::Value(of) => {
                    let one = if of.list {
                        Term::call("join", vec![of.plain(), Term::text(" ")])
                    } else {
                        Term::call("cast", vec![of.plain()]).with("to", "string")
                    };
                    let of = Term::call("coalesce", vec![one, Term::text("Null")]);
                    Val::made(of, Kind::Str).into()
                }
            },
            ("strftime", [of, format]) => {
                let of = self.value(of, table);
                let format = self.value(format, table);
                let format = time::format(format.literal()?)?;
                let of = timed(of);
                let call = Term::call("format_time", vec![of]).with("format", format.as_str());
                Val::made(self.zoned(call), Kind::Str).into()
            }
            ("relative_time", [of, modifier]) => {
                let of = self.value(of, table);
                let modifier = self.value(modifier, table);
                let now = under(of.term.draft(), "run").is_some();
                let at = timed(of);
                // The answer has whole seconds, as `now()` has.
                let at = if now {
                    at
                } else {
                    Term::call("bin", vec![at]).with("width", "1s")
                };
                let at = self.relative(at, modifier.literal()?.trim())?;
                Val::made(at, Kind::Time).into()
            }
            ("round", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let digits = match rest {
                    [digits] => self.value(digits, table).integer()?,
                    _ => 0,
                };
                let of = Term::call("round", vec![of.plain()])
                    .with("digits", crate::form::int(digits))
                    .with("half", "up");
                Val {
                    whole: digits <= 0,
                    ..Val::made(of, Kind::Num)
                }
                .into()
            }
            ("log", [of, rest @ ..]) if rest.len() < 2 => {
                let of = self.value(of, table);
                let base = match rest {
                    [base] => self.value(base, table).integer().filter(|n| *n > 1)?,
                    _ => 10,
                };
                self.digits();
                let of = Term::call("log", vec![of.plain()]).with("base", crate::form::int(base));
                Val::made(of, Kind::Num).into()
            }
            ("min" | "max", _) if !args.is_empty() => {
                let all = args.iter().map(|a| self.value(a, table).plain()).collect();
                let each = Term::call("list_map", vec![Term::call("list_concat", all)])
                    .with("as", "it")
                    .with(
                        "do",
                        Term::call(
                            "coalesce",
                            vec![number(Term::element("it")), Term::element("it")],
                        ),
                    );
                let sorted = Term::call("list_sort", vec![each]);
                let of = element(sorted, if name == "min" { 0 } else { -1 });
                Val::made(of, Kind::Text).into()
            }
            _ => return None,
        };
        Some(made)
    }

    /// The one field that the condition of an `mvfilter` reads.
    // unproved(pending #5244)
    fn only_field(&self, of: &Expr, table: &Table) -> Option<(String, Val)> {
        let mut name: Option<String> = None;
        for read in reads(of) {
            let (Read::Name(here) | Read::Field(here)) = read else {
                continue;
            };
            if name.as_ref().is_some_and(|n| *n != here) {
                return None;
            }
            name = Some(here);
        }
        let name = name?;
        let of = self.field(&name, table);
        Some((name, of))
    }

    /// `case`, and `validate`, which gives the value of the first condition that
    /// is not true.
    // unproved(pending #5244)
    fn cases(&mut self, args: &[Expr], table: &Table, not: bool) -> Val {
        let mut cases = Vec::new();
        let mut kinds = Vec::new();
        let mut list = false;
        for [test, value] in args.as_chunks::<2>().0 {
            let test = self.test(test, table);
            let test = if not {
                Predicate::not(Predicate::settle(test))
            } else {
                test
            };
            let value = self.value(value, table);
            kinds.push(plain_kind(value.kind));
            list |= value.list;
            cases.push((test, value.plain()));
        }
        let kind = kinds
            .first()
            .copied()
            .filter(|k| kinds.iter().all(|other| other == k))
            .unwrap_or(Kind::Text);
        Val::made(Term::choose(cases, None), kind).listed(list)
    }
}

impl Val {
    // unproved(pending #5244)
    fn kind_of_one(&self) -> Kind {
        if self.kind == Kind::Num {
            Kind::Num
        } else {
            Kind::Text
        }
    }
}

// unproved(pending #5244)
const fn plain_kind(of: Kind) -> Kind {
    match of {
        Kind::Time => Kind::Num,
        kind => kind,
    }
}

/// A value as a time of the module's.
// unproved(pending #5244)
pub(super) fn timed(of: Val) -> Term {
    if of.kind == Kind::Time {
        of.term
    } else {
        super::table::moment(of.term)
    }
}

/// `isnum`, `isstr` and `isint`: a field's text is a number when it reads as
/// one, and what a function made is what the function makes.
// unproved(pending #5244)
fn typed(name: &str, of: &Val) -> Option<Predicate> {
    let there = Predicate::present(Term::call("cast", vec![of.plain()]).with("to", "string"));
    Some(match (name, of.kind) {
        ("isnum", Kind::Str) if !of.field => Predicate::literal(Truth::False),
        ("isnum", Kind::Num | Kind::Time) => there,
        ("isnum", _) => Predicate::present(number(of.plain())),
        ("isstr", Kind::Num | Kind::Time) if !of.field => Predicate::literal(Truth::False),
        ("isstr", _) => there,
        ("isint", Kind::Num) if of.whole => there,
        ("isint", Kind::Str) if !of.field => Predicate::literal(Truth::False),
        ("isint", Kind::Str | Kind::Text) => matches(of.plain(), r"^[+-]?\d+$"),
        // `2.5*2` is `5.0` to Splunk, and no whole number.
        _ => return None,
    })
}

/// `substr`, from 1, or from the end.
// unproved(pending #5244)
fn cut(of: &Term, start: i64, many: Option<i64>) -> Term {
    let none = || Term::constant(Constant::Missing);
    if many.is_some_and(|n| n < 0) {
        return none();
    }
    let length = || Term::call("length", vec![of.again()]).with("unit", "char");
    let (from, reaches) = if start < 0 {
        let back = start.saturating_neg();
        (
            Term::call("subtract", vec![length(), whole(back)]),
            is(length(), Op::Ge, whole(back)),
        )
    } else {
        let from = (start - 1).max(0);
        (whole(from), is(length(), Op::Ge, whole(from)))
    };
    let mut args = vec![of.again(), from];
    args.extend(many.map(whole));
    let piece = Term::call("substring", args).with("unit", "char");
    Term::choose(vec![(reaches, piece)], None)
}

/// The values from one place of a list to another, both included.
// unproved(pending #5244)
fn piece(of: &Term, from: i64, to: i64) -> Option<Term> {
    let slice = |of: Term, from: Term, many: Option<Term>| {
        let mut args = vec![of, from];
        args.extend(many);
        Term::call("slice", args)
    };
    let many = to.checked_sub(from)?.checked_add(1)?;
    let upto = |to: i64| {
        let size = Term::call("size", vec![of.again()]);
        Term::call("add", vec![size, whole(to + 1)])
    };
    match (from >= 0, to >= 0) {
        (true, true) | (false, false) if many < 1 => None,
        (true, true) => Some(slice(of.again(), whole(from), Some(whole(many)))),
        (_, false) if to == -1 => Some(slice(of.again(), whole(from), None)),
        (true, false) => {
            let head = slice(of.again(), whole(0), Some(upto(to)));
            Some(slice(head, whole(from), None))
        }
        (false, false) => {
            let head = slice(of.again(), whole(0), Some(upto(to)));
            Some(slice(head, whole(-many), None))
        }
        (false, true) => None,
    }
}

/// A text with what a pattern matches replaced. An empty text stays, also where
/// the pattern would match it.
// unproved(pending #5244)
pub(super) fn swapped(of: Term, regex: &str, new: &str, first: bool) -> Term {
    let (what, case) = pattern(regex);
    let swap = Term::call(
        "replace",
        vec![of.again(), Term::text(what), Term::text(new)],
    )
    .with("dialect", Dialect::Pcre)
    .with("case", case);
    let swap = if first {
        swap.with("first", true)
    } else {
        swap
    };
    if !what.contains(['*', '?', '|', '^', '$', '{', '(']) && !what.is_empty() {
        return swap;
    }
    let empty = is(of.again(), Op::Eq(None), Term::text(""));
    Term::choose(vec![(empty, of)], Some(swap))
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
    match numbers::number(of) {
        Some(numbers::Number::Whole(n)) => {
            let term = whole(n);
            Val {
                whole: true,
                ..Val::made(term, Kind::Num)
            }
        }
        Some(numbers::Number::Real(bits)) => {
            let double = Constant::Real(numbers::double(bits));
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
