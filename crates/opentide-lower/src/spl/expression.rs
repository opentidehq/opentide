//! The expressions of `eval` and `where`.
//!
//! Splunk's fields hold texts, and what a comparison compares is said by how
//! its sides are written: a number asks for numbers, a quoted text for texts,
//! and two fields are numbers when both read as one.
//!
//! Verus: out of scope (rule 4): it reads a `rowan` tree; `crate::seal` checks what it
//! makes

use opentide_spl::SyntaxKind as K;
use opentide_spl::SyntaxNode as Node;

use super::Lowering;
use super::table::{Kind, Table, element, full, number, seconds, whole};
use super::time;
use super::tree::{self, Cond, nodes, quoted, text, unescaped};
use crate::form::{Argument, Boxed, Choice, Constant, Json, Op, Predicate, Term, Why, under};
use crate::profile::{Given, Lowers, Row};
use crate::words::{As, Case, Dialect, Elements, Span, Truth, Wildcards};
use opentide_mir::Kind as Is;

/// A value.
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

impl Val {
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

    /// It as Splunk's number or text: a time is its seconds.
    pub(super) fn plain(&self) -> Term {
        if self.kind == Kind::Time {
            seconds(self.term.again())
        } else {
            self.term.again()
        }
    }

    fn wants_number(&self) -> bool {
        self.kind == Kind::Num && !self.field
    }

    fn wants_text(&self) -> bool {
        self.kind == Kind::Str && !self.field
    }

    /// The text it is, where it is one the search writes.
    pub(super) fn literal(&self) -> Option<&str> {
        match self.term.as_constant() {
            Some((value, None)) => match &value.kind {
                Is::Str(of) => Some(of),
                _ => None,
            },
            _ => None,
        }
    }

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

/// The two languages of Splunk's conditions.
#[derive(Clone, Copy)]
pub(super) enum Grammar {
    Search,
    Expression,
}

/// An undecided comparison is false, in both grammars, but for an order that
/// `search` negates. A pattern reads a number as its text, which every field
/// of Splunk is.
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
    let test = Predicate::test(of, op, vec![value], Truth::False);
    if on_text {
        test.converted(As::Str)
    } else {
        test
    }
}

/// A pattern without a leading `(?i)`, and the letter case that says.
pub(super) fn pattern(of: &str) -> (&str, Case) {
    of.strip_prefix("(?i)")
        .map_or((of, Case::Exact), |rest| (rest, Case::Simple))
}

/// Whether a text matches a regular expression somewhere, as `match` and
/// `regex` ask.
pub(super) fn matches(of: Term, regex: &str) -> Predicate {
    let (regex, case) = pattern(regex);
    is(
        of,
        Op::Regex(Choice::of(case), Dialect::Pcre, "", Span::Part),
        Term::text(regex),
    )
}

/// `\1` as the module writes a group, and a dollar sign as it writes one.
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

fn levels(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(levels).max().unwrap_or(0),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| levels(v)).max().unwrap_or(0),
        _ => 0,
    }
}

fn parts(of: &Json) -> usize {
    match &of.kind {
        Is::List(items) => 1 + items.iter().map(parts).sum::<usize>(),
        Is::Object(members) => 1 + members.iter().map(|(_, v)| parts(v)).sum::<usize>(),
        _ => 1,
    }
}

impl Lowering<'_> {
    /// The box of a part this does not lower.
    fn unknown(&self, of: &Node, table: &Table) -> Val {
        let name = tree::command(of);
        let args = self.read_by(of, table);
        Val::made(
            Term::boxed(Boxed::new(&name, Why::Unsupported, args)),
            Kind::Text,
        )
        .listed(true)
    }

    /// The fields a part reads, for the arguments of its box.
    fn read_by(&self, of: &Node, table: &Table) -> Vec<Argument> {
        let mut args = Vec::new();
        let mut names: Vec<String> = Vec::new();
        for node in of.descendants() {
            let called = node.parent().is_some_and(|p| {
                p.kind() == K::FUNCTION_CALL && p.children().next().as_ref() == Some(&node)
            });
            match node.kind() {
                K::IDENTIFIER if !called => {
                    let name = text(&node);
                    if !names.contains(&name) {
                        args.push(Argument::Of(self.field(&name, table).term));
                        names.push(name);
                    }
                }
                K::STR | K::NUMBER => args.push(Argument::Of(Term::text(&tree::name(&node)))),
                _ => {}
            }
        }
        if args.len() > 200 {
            return vec![Argument::Row];
        }
        args
    }

    /// A field.
    pub(super) fn field(&self, name: &str, table: &Table) -> Val {
        if let Some((list, element)) = &self.element
            && list == name
        {
            return Val {
                field: true,
                ..Val::made(Term::element(element), Kind::Text)
            };
        }
        let column = table.column(name);
        Val {
            term: table.read(name),
            kind: column.kind,
            list: column.list,
            field: true,
            whole: false,
        }
    }

    /// An expression as a condition.
    pub(super) fn test(&mut self, of: &Node, table: &Table) -> Predicate {
        self.cond(&tree::condition(of), table, Grammar::Expression)
    }

    /// A condition, with the shape it is written in.
    pub(super) fn cond(&mut self, of: &Cond, table: &Table, grammar: Grammar) -> Predicate {
        let made = match of {
            Cond::All(all) => {
                Predicate::all(all.iter().map(|c| self.cond(c, table, grammar)).collect())
            }
            Cond::Any(any) => {
                Predicate::some_of(any.iter().map(|c| self.cond(c, table, grammar)).collect())
            }
            Cond::Not(one, _) => {
                self.negated = !self.negated;
                let one = self.cond(one, table, grammar);
                self.negated = !self.negated;
                Predicate::not(Predicate::settle(one))
            }
            Cond::Xor(a, b) => {
                let a = Term::bool(Predicate::settle(self.cond(a, table, grammar)));
                let b = Term::bool(Predicate::settle(self.cond(b, table, grammar)));
                let made = is(a, Op::Eq(None), b).negated();
                if levels(made.draft()) > DEEP {
                    let (span, via) = self.at(of.range());
                    let unknown = Boxed::new("xor", Why::Unsupported, vec![Argument::Row]);
                    Predicate::truth(Term::boxed(unknown).at(span, &via))
                } else {
                    made
                }
            }
            Cond::One(node) => match grammar {
                Grammar::Search => self.search_test(node, table),
                Grammar::Expression => self.expression_test(node, table),
            },
        };
        let (span, via) = self.at(of.range());
        made.at(span, &via)
    }

    fn expression_test(&mut self, of: &Node, table: &Table) -> Predicate {
        match self.made(of, table) {
            Made::Test(test) => test,
            // `where x` is an error in Splunk, unless what it calls is not
            // known here.
            Made::Value(value) => {
                let (span, via) = self.place(of);
                Predicate::truth(value.term.at(span, &via))
            }
        }
    }

    /// An expression as a value.
    pub(super) fn value(&mut self, of: &Node, table: &Table) -> Val {
        match self.made(of, table) {
            Made::Value(value) => {
                let (span, via) = self.place(of);
                Val {
                    term: value.term.at(span, &via),
                    ..value
                }
            }
            // "Fields cannot be assigned a boolean result."
            Made::Test(test) => {
                let (span, via) = self.place(of);
                Val::made(Term::bool(test).at(span, &via), Kind::Text)
            }
        }
    }

    pub(super) fn made(&mut self, of: &Node, table: &Table) -> Made {
        match of.kind() {
            K::IDENTIFIER => self.names(&text(of), table).into(),
            K::NUMBER => constant(&text(of)).into(),
            K::STR => {
                let written = text(of);
                match quoted(&written) {
                    Some((inside, '\'')) => self.field(inside, table).into(),
                    Some((inside, _)) => {
                        Val::made(Term::text(&unescaped(inside)), Kind::Str).into()
                    }
                    None => Val::made(Term::text(&written), Kind::Str).into(),
                }
            }
            K::BOOLEAN => self.field(&text(of), table).into(),
            K::PAREN_EXPR => match of.children().next() {
                Some(inner) => self.made(&inner, table),
                None => self.unknown(of, table).into(),
            },
            K::UNARY_EXPR => self.unary(of, table),
            K::BIN_EXPR => self.binary(of, table),
            K::FUNCTION_CALL => self.call(of, table),
            K::MACRO_CALL => {
                let of = macro_box(of, vec![Argument::Row]);
                Val::made(Term::boxed(of), Kind::Text).listed(true).into()
            }
            _ => self.unknown(of, table).into(),
        }
    }

    /// A name without quotes, in which a point puts two fields together.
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

    fn unary(&mut self, of: &Node, table: &Table) -> Made {
        let Some(inner) = of.children().next() else {
            return self.unknown(of, table).into();
        };
        match tree::tokens(of).first() {
            Some(K::MINUS) => {
                let value = self.value(&inner, table);
                if let Some(n) = value.integer() {
                    return Val {
                        whole: true,
                        ..Val::made(whole(n.saturating_neg()), Kind::Num)
                    }
                    .into();
                }
                self.arithmetic("subtract", constant("0"), value).into()
            }
            Some(K::PLUS) => {
                let value = self.value(&inner, table);
                self.arithmetic("add", constant("0"), value).into()
            }
            _ => Made::Test(self.test(of, table)),
        }
    }

    fn binary(&mut self, of: &Node, table: &Table) -> Made {
        let joins = tree::tokens(of);
        let sides = nodes(of);
        let Some(first) = joins.first().copied() else {
            return self.unknown(of, table).into();
        };
        if sides.len() != joins.len() + 1 {
            return self.unknown(of, table).into();
        }
        match first {
            K::AND_KW | K::AND_LOWER_KW | K::OR_KW | K::OR_LOWER_KW | K::XOR_KW => {
                Made::Test(self.test(of, table))
            }
            K::PLUS | K::MINUS | K::DOT | K::STAR | K::SLASH | K::PERCENT => {
                let mut sides = sides.iter();
                let mut value = match sides.next() {
                    Some(side) => self.value(side, table),
                    None => return self.unknown(of, table).into(),
                };
                for (join, side) in joins.iter().zip(sides) {
                    let right = self.value(side, table);
                    value = self.operate(*join, value, right);
                    let made = value.term.draft();
                    if parts(made) > 20_000 || levels(made) > DEEP {
                        return self.unknown(of, table).into();
                    }
                }
                value.into()
            }
            _ => {
                // `a < b < c` is an error in Splunk.
                let [left, right] = sides.as_slice() else {
                    return self.unknown(of, table).into();
                };
                let tested = self.value(left, table);
                match first {
                    K::IN_KW | K::IN_LOWER_KW => {
                        let values = nodes(right).iter().map(|v| self.value(v, table)).collect();
                        Made::Test(self.one_of(&tested, values))
                    }
                    K::LIKE_KW | K::LIKE_LOWER_KW => {
                        let pattern = self.value(right, table);
                        self.like(&tested, &pattern)
                            .map_or_else(|| self.unknown(of, table).into(), Made::Test)
                    }
                    _ => {
                        let value = self.value(right, table);
                        let written = joined(first);
                        Made::Test(self.compare(first, &tested, value).written(written))
                    }
                }
            }
        }
    }

    fn operate(&mut self, join: K, left: Val, right: Val) -> Val {
        let concat =
            |left: &Val, right: &Val| Term::call("concat", vec![left.plain(), right.plain()]);
        match join {
            K::DOT => Val::made(concat(&left, &right), Kind::Str),
            K::PLUS => {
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
            K::MINUS => self.arithmetic("subtract", left, right),
            K::STAR => self.arithmetic("multiply", left, right),
            K::SLASH => self.arithmetic("divide", left, right),
            _ => self.arithmetic("modulo", left, right),
        }
    }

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
    pub(super) fn compare(&mut self, join: K, left: &Val, right: Val) -> Predicate {
        let not = matches!(join, K::NE | K::LT_GT);
        let equal = not || matches!(join, K::EQ | K::EQ2);
        let op = || match join {
            K::LT => Op::Lt,
            K::LE => Op::Le,
            K::GT => Op::Gt,
            K::GE => Op::Ge,
            _ => Op::Eq(None),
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
            .map(|v| self.compare(K::EQ, tested, v))
            .collect();
        Predicate::some_of(of)
    }

    fn like(&self, tested: &Val, pattern: &Val) -> Option<Predicate> {
        // A backslash escapes nothing here, as it would in the module.
        let written = pattern.literal()?.replace('\\', "\\\\");
        Some(is(
            tested.plain(),
            Op::Glob(Choice::of(Case::Exact), Wildcards::Sql),
            Term::text(&written),
        ))
    }

    fn arguments(of: &Node) -> Vec<Node> {
        of.children().skip(1).collect()
    }

    /// A call of a function.
    fn call(&mut self, of: &Node, table: &Table) -> Made {
        let Some(name) = of.children().next().map(|n| tree::word(&n)) else {
            return self.unknown(of, table).into();
        };
        let args = Self::arguments(of);
        let profile = self.session.profile;
        let made = match profile.row("eval", &name) {
            Some(row) => match &row.lowers {
                Lowers::Code(_) => self.coded(&name, &args, table),
                Lowers::Term(_) | Lowers::Test(_) => self.filled(&name, row, &args, table),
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
        let boxed = self.boxed("eval", &name, args);
        let row = profile.row("eval", &name);
        if row.is_some_and(|r| r.gives.as_deref() == Some("bool")) {
            return Made::Test(self.unsure(boxed));
        }
        Val::made(Term::boxed(boxed), Kind::Text)
            .listed(true)
            .into()
    }

    /// A row whose expression is in the profile.
    fn filled(&mut self, name: &str, row: &Row, args: &[Node], table: &Table) -> Option<Made> {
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
    fn needless(&mut self, of: &Node, because: &'static str) {
        let (at, via) = self.place(of);
        if via.is_empty() {
            self.session.leave_out(at, because);
        }
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each function")]
    fn coded(&mut self, name: &str, args: &[Node], table: &Table) -> Option<Made> {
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
                let same = self.compare(K::EQ, &a, b);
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
                let name = tree::name(field);
                let of = self.value(field, table);
                if !of.field {
                    return None;
                }
                let inner = self.element.replace((name, "it".to_owned()));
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
                let at = self.relative(at, modifier.literal()?)?;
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
    fn only_field(&self, of: &Node, table: &Table) -> Option<(String, Val)> {
        let mut name: Option<String> = None;
        for node in of.descendants() {
            let called = node.parent().is_some_and(|p| {
                p.kind() == K::FUNCTION_CALL && p.children().next().as_ref() == Some(&node)
            });
            let here = match node.kind() {
                K::IDENTIFIER if !called => text(&node),
                K::STR => match quoted(&text(&node)) {
                    Some((inside, '\'')) => inside.to_owned(),
                    _ => continue,
                },
                _ => continue,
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
    fn cases(&mut self, args: &[Node], table: &Table, not: bool) -> Val {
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
    fn kind_of_one(&self) -> Kind {
        if self.kind == Kind::Num {
            Kind::Num
        } else {
            Kind::Text
        }
    }
}

const fn plain_kind(of: Kind) -> Kind {
    match of {
        Kind::Time => Kind::Num,
        kind => kind,
    }
}

/// A value as a time of the module's.
pub(super) fn timed(of: Val) -> Term {
    if of.kind == Kind::Time {
        of.term
    } else {
        super::table::moment(of.term)
    }
}

/// `isnum`, `isstr` and `isint`: a field's text is a number when it reads as
/// one, and what a function made is what the function makes.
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
pub(super) fn constant(of: &str) -> Val {
    let of = of.trim();
    if let Ok(n) = of.parse::<i64>() {
        return Val {
            whole: true,
            ..Val::made(whole(n), Kind::Num)
        };
    }
    match of.parse::<f64>() {
        Ok(n) if n.is_finite() => Val::made(Term::constant(Constant::Real(n)), Kind::Num),
        _ => Val::made(Term::text(of), Kind::Str),
    }
}

/// A macro nobody gave: a box over `args`, and what the call gives it.
pub(super) fn macro_box(of: &Node, mut args: Vec<Argument>) -> Boxed {
    let written = text(of);
    if let Some((_, given)) = written.trim_matches('`').split_once('(') {
        let given = given.trim_end();
        args.push(Argument::Of(Term::text(
            given.strip_suffix(')').unwrap_or(given),
        )));
    }
    Boxed::new(&macro_name(of), Why::Unresolved, args)
}

/// A macro's name as it is called, without its arguments.
fn macro_name(of: &Node) -> String {
    let written = text(of);
    let inside = written.trim_matches('`');
    let name = inside.split('(').next().unwrap_or(inside).trim();
    format!("`{name}`")
}

const fn joined(of: K) -> &'static str {
    match of {
        K::EQ => "=",
        K::EQ2 => "==",
        K::NE => "!=",
        K::LT_GT => "<>",
        K::LT => "<",
        K::LE => "<=",
        K::GT => ">",
        _ => ">=",
    }
}
